"""The trusted proof checker: Lean 4's kernel plus a guard.

A proof is a Lean tactic script for a fixed statement.  It is credited only if
all of these hold:

  1. Lean compiles the attempt, with no error, within the heartbeat budget.
  2. The proved statement is the stated one (compared as Lean expressions).
  3. Every library constant the proof uses, followed through any auxiliary
     declarations the tactics generate, comes strictly before the target in
     the library (or is a bridge lemma).  The compiled library holds all 999
     theorems, so this is what stops a proof from citing the target itself
     or anything proved after it.
  4. The proof rests on no axiom beyond the library's own and Lean's three
     standard ones (propext, Classical.choice, Quot.sound): no sorryAx, no
     native_decide (Lean.ofReduceBool), no axiom of its own.

The check runs in two separate Lean processes, so that nothing in the
attempt can influence the verdict:

  A. Attempt.lean, holding only the attempt, is compiled to Attempt.olean.
  B. Guard.lean imports it and reports 2-4, every line tagged with a random
     nonce the attempt never sees.  Only B's output is read.

Before A, the attempt text is rejected if it contains anything that could act
outside a tactic proof (commands, metaprogramming, options): see FORBIDDEN.
"""
from __future__ import annotations

import os
import re
import secrets
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass, field

from . import library

HEARTBEATS = 400_000          # Lean's deterministic work budget per attempt
WALL_SECONDS = 180            # backstop only; the budget is the heartbeats
ALLOWED_CORE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Anything that could step outside the tactic proof: a new command (#eval,
# axiom, theorem, namespace, end ...), metaprogramming that runs code at
# elaboration time, or an option that would lift the budget.
FORBIDDEN = re.compile(
    r"(#\w+)|(\+native)|\b(axiom|axioms|theorem|lemma|def|abbrev|instance|example|structure|class|inductive|"
    r"namespace|section|end|import|open\s+Lean|set_option|attribute|macro|macro_rules|syntax|elab|"
    r"elab_rules|run_tac|run_cmd|run_elab|by_elab|unsafe|opaque|initialize|builtin_initialize|"
    r"implemented_by|extern|native_decide|decl_name%|dbg_trace|Lean\.|IO\.)\b"
)


@dataclass
class Verdict:
    ok: bool
    reason: str                       # "ok", or why not
    used: list[str] = field(default_factory=list)
    axioms: list[str] = field(default_factory=list)
    seconds: float = 0.0


def lean_bin() -> str:
    b = os.environ.get("FPBENCH_LEAN") or shutil.which("lean")
    if not b:
        raise RuntimeError("Lean 4 not found: put `lean` (v4.34.0) on PATH or set FPBENCH_LEAN")
    return b


def lib_dir() -> str:
    """Folder with MegLib.olean and Bridge.olean (see fpbench.build)."""
    d = os.environ.get("FPBENCH_LEAN_LIB") or os.path.join(
        os.path.expanduser("~"), ".cache", "formal-proof-bench", "lean")
    if not (os.path.exists(os.path.join(d, "MegLib.olean")) and os.path.exists(os.path.join(d, "Bridge.olean"))):
        raise RuntimeError(f"compiled library not found in {d}: run `python -m fpbench.build`")
    return d


def screen(tactic: str) -> str | None:
    """Why the attempt text is refused before Lean sees it, or None."""
    if not tactic.strip():
        return "empty proof"
    m = FORBIDDEN.search(tactic)
    if m:
        return f"forbidden in a proof: {m.group(0).strip()!r}"
    return None


_GUARD = r'''import Lean
import Attempt
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let tag := "{tag}"
  let some att := env.find? `Megalodon.{att} | IO.println s!"{tag} missing"
  let some ref := env.find? `Megalodon.{ref} | IO.println s!"{tag} noref"
  let refType ← match ref.value? with
    | some v => pure v
    | none => pure ref.type
  IO.println s!"{tag} samestmt {att.type == refType}"
  let some attMod := env.getModuleIdx? `Attempt | IO.println s!"{tag} nomodule"
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`Megalodon.{att}]
  let mut used : Array Name := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if env.getModuleIdxFor? n != some attMod then
      used := used.push n
      continue
    for c in ci.type.getUsedConstants do todo := todo.push c
    if let some v := ci.value? (allowOpaque := true) then
      for c in v.getUsedConstants do todo := todo.push c
  IO.println s!"{tag} used {String.intercalate " " (used.toList.map toString)}"
  let axs ← collectAxioms `Megalodon.{att}
  IO.println s!"{tag} axioms {String.intercalate " " (axs.toList.map toString)}"
  IO.println s!"{tag} done"
'''


def _leak(used: list[str], limit: int, index: dict[str, int]) -> str | None:
    """The first used library constant not strictly before position limit."""
    for u in used:
        if not u.startswith("Megalodon."):
            continue                           # Lean core
        short = u[len("Megalodon."):]
        if short in library.BRIDGE_LEMMAS:
            continue
        i = index.get(short)
        if i is None:
            i = index.get(short.split(".")[0])  # Megalodon.and.eq_1 belongs to `and`
        if i is None or i >= limit:
            return u
    return None


def check(statement: str, tactic: str, limit: int, heartbeats: int = HEARTBEATS) -> Verdict:
    """Is `tactic` a proof of `statement` (Lean text after the theorem name,
    e.g. " : (forall x : set, ...)") from the library declarations before
    position `limit`?"""
    t0 = time.monotonic()
    why = screen(tactic)
    if why:
        return Verdict(False, why)
    lean, lib = lean_bin(), lib_dir()
    nonce = secrets.token_hex(8)
    att, ref = f"attempt_{nonce}", f"stmt_{nonce}"
    body = "".join(f"    {ln}\n" for ln in tactic.strip("\n").splitlines())
    attempt = (
        "import MegLib\nimport Bridge\n"
        f"set_option maxHeartbeats {heartbeats}\nset_option maxRecDepth 8000\n"
        "set_option linter.unusedVariables false\n"
        "namespace Megalodon\n"
        f"theorem {att}{statement} := by\n{body}"
        "end Megalodon\n"
    )
    stmt_type = statement.strip()
    if stmt_type.startswith(":"):
        stmt_type = stmt_type[1:].strip()
    with tempfile.TemporaryDirectory(prefix="fpbench_") as tmp:
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([lib, tmp])}
        with open(os.path.join(tmp, "Attempt.lean"), "w", encoding="utf-8") as f:
            f.write(attempt)
        try:
            a = subprocess.run([lean, "-o", os.path.join(tmp, "Attempt.olean"), "Attempt.lean"],
                               cwd=tmp, env=env, capture_output=True, text=True, timeout=WALL_SECONDS)
        except subprocess.TimeoutExpired:
            return Verdict(False, "time limit", seconds=time.monotonic() - t0)
        out = a.stdout + a.stderr
        if a.returncode != 0 or re.search(r":\d+:\d+: error", out):
            # the first error with the lines after it (Lean prints the open goals there)
            lines = out.splitlines()
            at = next((i for i, l in enumerate(lines) if ": error" in l), None)
            if at is None:
                msg = out.strip()[:200]
            else:
                rest = [lines[at].split(": error", 1)[-1].lstrip(": ").strip()]
                for l in lines[at + 1:]:
                    if re.search(r":\d+:\d+: (error|warning|info)", l):
                        break
                    rest.append(l)
                msg = "\n".join(rest).strip()
            if "heartbeats" in msg:
                return Verdict(False, "budget exhausted (heartbeats)", seconds=time.monotonic() - t0)
            return Verdict(False, "Lean error: " + msg[:1500], seconds=time.monotonic() - t0)
        # the stated type, elaborated in the guard's own context, to compare with
        tag = f"GUARD_{secrets.token_hex(8)}"
        guard = _GUARD.replace("{tag}", tag).replace("{att}", att).replace("{ref}", ref)
        guard = guard.replace("import Attempt\n", "import Attempt\nnamespace Megalodon\n"
                              f"noncomputable def {ref} : Prop := {stmt_type}\nend Megalodon\n", 1)
        with open(os.path.join(tmp, "Guard.lean"), "w", encoding="utf-8") as f:
            f.write(guard)
        try:
            g = subprocess.run([lean, "Guard.lean"], cwd=tmp, env=env, capture_output=True,
                               text=True, timeout=WALL_SECONDS)
        except subprocess.TimeoutExpired:
            return Verdict(False, "guard time limit", seconds=time.monotonic() - t0)
        gout = g.stdout + g.stderr
    secs = time.monotonic() - t0
    line = lambda key: re.search(rf"^{tag} {key} ?(.*)$", gout, re.M)
    same = line("samestmt")
    if not same or same.group(1).strip() != "true":
        return Verdict(False, "statement changed", seconds=secs)
    used_m, ax_m = line("used"), line("axioms")
    if not used_m or not ax_m or not line("done"):
        return Verdict(False, "guard incomplete", seconds=secs)
    used, axioms = used_m.group(1).split(), ax_m.group(1).split()
    if "sorryAx" in used or "sorryAx" in axioms:
        return Verdict(False, "uses sorry", used, axioms, secs)
    allowed = {f"Megalodon.{d.name}" for d in library.load() if d.kind == "axiom"} | ALLOWED_CORE_AXIOMS
    extra = sorted(set(axioms) - allowed)
    if extra:
        return Verdict(False, "axioms not allowed: " + " ".join(extra), used, axioms, secs)
    leak = _leak(used, limit, library.index_of())
    if leak:
        return Verdict(False, f"cites {leak}, which is not before the target", used, axioms, secs)
    return Verdict(True, "ok", used, axioms, secs)
