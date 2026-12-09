"""omegaeval adapter: prove a theorem of the Megalodon library in Lean 4.

One episode is one theorem.  The agent sees its statement and may use only the
declarations before it.  Each reply is one of

    a Lean tactic proof          (optionally inside a ```lean block): checked by Lean's kernel
    search WORDS                 earlier declarations whose name or statement contains every word
    show NAME                    one earlier declaration in full (a theorem without its proof)

within a budget of MAX_REPLIES replies, at most MAX_ATTEMPTS of them proofs.
Utility is 1 when the kernel accepts a proof (see lean_check for the rules),
else 0.  Scoring is deterministic: no judge.

Tasks
    public   the 999 theorems, seed n = the n-th theorem in library order
    sample   50 of them, spread over the library, for quick runs
    fresh    theorems that were never published, read from a private file
             (option fresh_path, JSON Lines: name, statement, after); scored apart
"""
from __future__ import annotations

import json
import os
import re

from omegaeval.envs.base import Environment, Observation, Receipt

from . import lean_check, library

MAX_REPLIES = 25
MAX_ATTEMPTS = 8
SEARCH_HITS = 15
_FENCE = re.compile(r"```(?:lean4?|Lean)?[ \t]*(?:\n|(?=\S))(.*?)```", re.S)

_cache: dict[tuple, lean_check.Verdict] = {}      # (statement, proof, limit) -> verdict


class Megalodon(Environment):
    id = "megalodon"
    label = "Megalodon/Lean"
    version = "0.1.0"

    # -- public ----------------------------------------------------------------
    def describe(self) -> dict:
        return {
            "id": self.id, "version": self.version,
            "name": "Megalodon theorems in Lean 4, proved from earlier declarations only",
            "kind": "interactive",
            "tasks": ["sample", "public"] + (["fresh"] if self.options.get("fresh_path") else []),
            "default_task": "sample",
            "observation": "text: the theorem's Lean statement and the rules; then the result of each reply",
            "actions": "free text: a Lean tactic proof, `search WORDS`, or `show NAME`",
            "utility": {"meaning": "1 if Lean's kernel accepts a proof of the unchanged statement that "
                                   "cites only earlier declarations and permitted axioms, within the budget; else 0",
                        "direction": "higher"},
            "brief": "Prove the theorem in Lean 4 from the library declarations before it.",
            "renderer": "card", "oracle": True, "scoring": "deterministic",
            "floor_policy": "reply `sorry`, which is never credited",
            "tool_policy": {"allow": ["send", "remember", "query", "pin", "episodes", "metta"],
                            "void_on_violation": True},
        }

    def reset(self, task: str, seed: int) -> Observation:
        self.task = task
        self.thm = self._instance(task, seed)
        self.replies = self.attempts = self.searches = 0
        self.solved = False
        self.gave_up = False
        self.last = None
        self.kernel_seconds = 0.0
        self.used: list[str] = []
        t = self.thm
        text = (
            f"Prove this theorem in Lean 4 (namespace Megalodon):\n\n"
            f"theorem {t['name']}{t['statement']}\n\n"
            f"You may use the {t['limit']} library declarations that come before it (axioms, definitions "
            f"and theorems), the bridge lemmas {', '.join(library.BRIDGE_LEMMAS)} (Megalodon's connectives "
            f"as Lean's), and Lean's core. Nothing after it, and not the theorem itself.\n\n"
            f"Reply with one of:\n"
            f"- a Lean tactic proof (the text after `:= by`), optionally in a ```lean block. Replies may "
            f"reach the benchmark joined onto one line, so separate tactics with `;` (or give a term with "
            f"`exact`), and do not repeat the theorem's header;\n"
            f"- search WORDS: earlier declarations whose name or statement contains every word;\n"
            f"- show NAME: one earlier declaration in full;\n"
            f"- give up: end the episode unproved.\n\n"
            f"Budget: {MAX_REPLIES} replies, at most {MAX_ATTEMPTS} of them proofs, "
            f"{lean_check.HEARTBEATS} Lean heartbeats per proof. A proof counts only if Lean's kernel "
            f"accepts it, it cites only earlier declarations, and it uses no axiom beyond the library's "
            f"and Lean's propext, Classical.choice and Quot.sound."
        )
        return self._obs(text)

    def parse_action(self, text: str) -> str | None:
        s = str(text).strip()
        if not s:
            return None
        if s.lower().strip(" .!") == "give up":
            return "give up"
        m = re.match(r"^(search|show)\s+(.+)$", s, re.I | re.S)
        if m:
            return f"{m.group(1).lower()} {' '.join(m.group(2).split())}"
        fence = _FENCE.search(s)
        proof = fence.group(1) if fence else s
        proof = proof.strip()
        if proof.startswith(":= by"):
            proof = proof[len(":= by"):]
        elif proof.startswith("by\n") or proof.startswith("by "):
            proof = proof[2:]
        proof = "\n".join(l.rstrip() for l in proof.strip("\n").splitlines())
        return f"prove {proof}" if proof.strip() else None

    def step(self, action: str | None) -> Receipt:
        self.replies += 1
        out = self.replies >= MAX_REPLIES
        if action is None:
            return Receipt(self._obs("Reply with a Lean tactic proof, `search WORDS` or `show NAME`."),
                           False, "unparseable", out, {})
        if action == "give up":
            self.last = "gave up"
            self.gave_up = True
            return Receipt(self._obs("Episode over: you gave up."), True, "gave up", True, {"verdict": "gave up"})
        verb, _, arg = action.partition(" ")
        if verb == "search":
            self.searches += 1
            return Receipt(self._obs(self._search(arg)), True, "search", out, {})
        if verb == "show":
            return Receipt(self._obs(self._show(arg)), True, "show", out, {})
        if self.attempts >= MAX_ATTEMPTS:
            return Receipt(self._obs(f"No proof attempts left ({MAX_ATTEMPTS} used)."), False,
                           "no attempts left", out, {})
        self.attempts += 1
        t = self.thm
        key = (t["statement"], arg, t["limit"])
        if key not in _cache:
            _cache[key] = lean_check.check(t["statement"], arg, t["limit"])
        v = _cache[key]
        self.kernel_seconds += v.seconds
        self.last = v.reason
        if v.ok:
            self.solved = True
            self.used = v.used
            return Receipt(self._obs("Accepted: Lean's kernel verified the proof."), True, "proved", True,
                           {"verdict": "ok"})
        left = MAX_ATTEMPTS - self.attempts
        return Receipt(self._obs(f"Not accepted: {v.reason}\n({left} proof attempts left)"), True,
                       "rejected", out or left == 0, {"verdict": v.reason})

    def render(self) -> dict:
        t = self.thm
        return {"type": "card", "title": t["name"], "question": f"theorem {t['name']}{t['statement']}",
                "choices": [], "answer": None}

    # -- privileged --------------------------------------------------------------
    @property
    def steps(self) -> int:
        """Replies so far (the harness reads the score only from envs with `steps`)."""
        return self.replies

    def score(self) -> dict:
        spent = self.replies >= MAX_REPLIES or self.attempts >= MAX_ATTEMPTS
        terminal = ("solved" if self.solved else "gave_up" if self.gave_up
                    else "budget_exhausted" if spent else "running")
        return {"success": self.solved, "utility": 1.0 if self.solved else 0.0, "terminal": terminal,
                "steps": self.replies,
                "metrics": {"theorem": self.thm["name"], "position": self.thm["limit"],
                            "proof_attempts": self.attempts, "searches": self.searches,
                            "kernel_seconds": round(self.kernel_seconds, 2), "last_verdict": self.last,
                            "cited": [u for u in self.used if u.startswith("Megalodon.")]}}

    def floor(self) -> float:
        return 0.0

    def ceiling(self) -> dict | None:
        return {"utility": 1.0, "steps": 1} if self.thm.get("proof") else None

    def max_steps(self) -> int:
        return MAX_REPLIES

    def solution(self) -> list[str] | None:
        p = self.thm.get("proof")
        return [f"exact ({p})"] if p else None

    def fingerprint(self) -> dict:
        fp = {"library": library.file_hash(library.MEGLIB, library.BRIDGE)}
        if self.options.get("fresh_path"):
            fp["fresh"] = library.file_hash(self.options["fresh_path"])
        return fp

    # -- internals -----------------------------------------------------------------
    def _instance(self, task: str, seed: int) -> dict:
        if task == "fresh":
            rows = _fresh(self.options["fresh_path"])
            r = rows[(seed - 1) % len(rows)]
            return {"name": r["name"], "statement": r["statement"],
                    "limit": library.index_of()[r["after"]] + 1, "proof": r.get("proof")}
        thms = library.theorems()
        if task == "sample":
            thms = thms[::20]
        elif task != "public":
            raise ValueError(f"unknown task {task!r}")
        d = thms[(seed - 1) % len(thms)]
        return {"name": d.name, "statement": d.header, "limit": d.index, "proof": d.proof}

    def _earlier(self):
        return library.load()[: self.thm["limit"]]

    def _search(self, words: str) -> str:
        ws = [w.lower() for w in words.split()]
        hits = [d for d in self._earlier() if all(w in d.statement().lower() for w in ws)]
        if not hits:
            return f"No earlier declaration contains: {words}"
        shown = [_short(d.statement()) for d in hits[:SEARCH_HITS]]
        more = f"\n... and {len(hits) - SEARCH_HITS} more; add words to narrow it" if len(hits) > SEARCH_HITS else ""
        return f"{len(hits)} earlier declarations match:\n" + "\n".join(shown) + more

    def _show(self, name: str) -> str:
        name = name.strip().removeprefix("Megalodon.")
        for d in self._earlier():
            if d.name == name:
                return d.statement()
        if name in library.BRIDGE_LEMMAS:
            return f"{name}: a bridge lemma, see Bridge.lean (Megalodon's connective as Lean's)"
        return f"No earlier declaration is named {name}."

    def _obs(self, text: str) -> Observation:
        return Observation(text, [], {"theorem": self.thm["name"], "replies": self.replies,
                                      "proof_attempts": self.attempts, "solved": self.solved},
                           expects_action=True, free_text=True)


def _short(s: str, n: int = 400) -> str:
    return s if len(s) <= n else s[:n] + " ..."


_FRESH: dict[str, list] = {}


def _fresh(path: str) -> list[dict]:
    if path not in _FRESH:
        _FRESH[path] = [json.loads(l) for l in open(os.path.expanduser(path), encoding="utf-8") if l.strip()]
    return _FRESH[path]
