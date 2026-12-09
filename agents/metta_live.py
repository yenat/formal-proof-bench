"""Prove a Lean statement over the Megalodon library with the MeTTa backward chainer, live.

    python agents/metta_live.py STATEMENT_JSONL [--first N] [--fuel F]

The statement (Lean text) is converted to the prover's MeTTa form, the prover runs on it with
only the library before the allowed position (prove-stmt), and a proof it finds is converted back
to a Lean term, to be checked by the benchmark's checker like any other answer.
Needs the prover (PROVER_DIR: the folder of prove.metta) and PeTTa (PETTA: its run.sh).
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from fpbench import library          # noqa: E402
from fresh import parse              # noqa: E402
from mlean import to_lean            # noqa: E402

PROVER_DIR = os.path.expanduser(os.environ.get("PROVER_DIR", "~/ai-mathematician/phase2/bc"))
PETTA = os.path.expanduser(os.environ.get("PETTA", "~/petta-work/PeTTa/run.sh"))
PREFIXED = {"and", "Empty", "False", "not", "or", "True", "Type"}     # meg_<name> in the MeTTa library


def _eta(t) -> bool:
    """t is  fun x : T => (f x)  with x not occurring in f."""
    from fresh import free
    b = t[3]
    return isinstance(b, list) and b[0] == "app" and b[2] == t[1] and t[1] not in free(b[1])


def to_metta(t, d=0, env=None) -> str:
    """Lean term tree (fresh.parse) -> the prover's typed-arrow s-expression; binders named by depth."""
    env = env or {}
    if isinstance(t, str):
        if t in env:
            return env[t]
        return f"meg_{t}" if t in PREFIXED else t
    k = t[0]
    if k in ("forall", "fun"):
        v = f"_b{d}"
        q = "∀" if k == "forall" else "λ"
        return f"({q} (: {v} {to_metta(t[2], d, env)}) {to_metta(t[3], d + 1, {**env, t[1]: v})})"
    if k == "->":
        return f"(-> {to_metta(t[1], d, env)} {to_metta(t[2], d + 1, env)})"
    head, args = t, []
    while isinstance(head, list) and head[0] == "app":
        args.append(head[2])
        head = head[1]
    return "(" + " ".join([to_metta(head, d, env)] + [to_metta(a, d, env) for a in reversed(args)]) + ")"


def sexp(s):
    toks = re.findall(r"\(|\)|[^\s()]+", s)
    pos = 0

    def go():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t != "(":
            return t
        out = []
        while toks[pos] != ")":
            out.append(go())
        pos += 1
        return out
    return go()


def _heads(t):
    """(conclusion head, premise heads) of a statement tree."""
    from fresh import strip, head
    pre, c = strip(t)
    h = lambda x: head(x) if isinstance(head(x), str) else None
    return h(c), [h(T) for k, _, T in pre if k == "->"]


def hints(statement: str, limit: int, n: int = 12) -> list[str]:
    """Earlier theorems likely to help, from the statement alone: a theorem whose conclusion has
    the goal's conclusion head (backward), or whose premises use heads among the goal's premises
    (forward).  Rarer heads count more."""
    import math
    from collections import Counter
    thms = [d for d in library.theorems() if d.index < limit]
    info = {}
    for d in thms:
        try:
            info[d.name] = _heads(parse(d.header.strip()[1:].strip()))
        except Exception:
            continue
    freq = Counter(c for c, _ in info.values())
    gc, gp = _heads(parse(statement.strip().lstrip(":").strip()))
    gp = {x for x in gp if x}
    score = {}
    for name, (c, ps) in info.items():
        s = 0.0
        if c and c == gc:
            s += 2 + 3 / math.log(2 + freq[c])
        s += sum(1 / math.log(2 + freq[p]) for p in set(ps) if p and p in gp)
        if c and c in gp:
            s += 0.5
        if s > 0:
            score[name] = s
    return sorted(score, key=lambda k: -score[k])[:n]


_RES = re.compile(r"\(HoleResult (\S+) (proved|failed|fuel) (\d+) (\d+) (.*)\)\s*$", re.M)


def prove(statement: str, limit: int, fuel: int = 1000, depth: int = 4, cap: int = 240, n_hints: int = 0, flags: tuple = (), first_hints: tuple = ()) -> dict:
    """statement: Lean text after the name (" : ..."); limit: library position it may use up to."""
    t0 = time.time()
    goal = to_metta(parse(statement.strip().lstrip(":").strip()))
    text = open(os.path.join(PROVER_DIR, "prove.metta"), encoding="utf-8").read()
    for fl in flags:                                  # e.g. NoCases, Rewrite
        text = text.replace("!(bc:load &lib)\n", f"!(bc:load &lib)\n!(add-atom &kb ({fl}))\n", 1)
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=PROVER_DIR, prefix="_live_", delete=False) as f:
        if n_hints:
            base = list(dict.fromkeys(list(first_hints) + hints(statement, limit, n_hints)))[:n_hints]
            hl = [f"meg_{h}" if h in PREFIXED else h for h in base]
            sizes = [k for k in (1, 3, 8, 12, 20, n_hints) if k <= n_hints]
            calls = "".join(f"!(add-atom &lib (Hints g{k} ({' '.join(hl[:k])})))\n"
                            f"!(println! (prove-stmt-hinted g{k} {limit} {goal} {depth} {fuel} g{k}))\n"
                            for k in dict.fromkeys(sizes))
            f.write(text + "\n" + calls)
        else:
            f.write(text + f"\n!(println! (prove-stmt goal {limit} {goal} {depth} {fuel}))\n")
        prog = f.name
    env = dict(os.environ, PETTA_STACK_LIMIT="2g", PETTA_TABLE_LIMIT="1g")
    try:
        r = subprocess.run(["bash", "-c", f'ulimit -v 3500000; exec sh "{PETTA}" "{prog}" --silent'],
                           cwd=PROVER_DIR, env=env, capture_output=True, text=True, timeout=cap)
        out = r.stdout
    except subprocess.TimeoutExpired:
        out = ""
    finally:
        os.remove(prog)
    ms = list(_RES.finditer(out))
    m = next((x for x in ms if x.group(2) == "proved"), ms[-1] if ms else None)
    row = {"status": m.group(2) if m else "no result", "goals": int(m.group(4)) if m else None,
           "seconds": round(time.time() - t0, 1)}
    if m and m.group(2) == "proved":
        names = {d.name for d in library.load()}
        row["lean"] = to_lean(sexp(m.group(5)), names)
    return row



# -- forward steps: facts that follow from the hypotheses by one library theorem ---------------

def _alpha_match(p, t, pvars, s):
    """One-way match of p (pattern variables pvars) against t, binders compared up to renaming."""
    if isinstance(p, str) and p in pvars:
        if p in s:
            return s if s[p] == t else None
        return {**s, p: t}
    if isinstance(p, str) or isinstance(t, str):
        return s if p == t else None
    if p[0] != t[0] or len(p) != len(t):
        return None
    if p[0] in ("forall", "fun"):
        s = _alpha_match(p[2], t[2], pvars, s)
        if s is None:
            return None
        from fresh import subst
        v = f"__a{len(s)}_{id(p) % 9973}"
        return _alpha_match(subst(p[3], {p[1]: v}), subst(t[3], {t[1]: v}), pvars - {p[1]}, s)
    for a, b in zip(p[1:], t[1:]):
        s = _alpha_match(a, b, pvars, s)
        if s is None:
            return None
    return s


def forward_facts(stmt_tree, limit: int, max_facts: int = 6, extra=()):
    """[(fact tree, Lean proof text)] for facts one library theorem gives from the goal's hypotheses
    (all its premises matched to hypotheses).  Hypotheses are named h1, h2, ... in prefix order."""
    from fresh import strip, subst, show, head as _h
    head = lambda x: _h(x) if isinstance(_h(x), str) else None
    key = lambda x: head(x) or (x[0] if isinstance(x, list) and x[0] in ("forall", "->") else None)
    pre, concl = strip(stmt_tree)
    hyps, k = [], 0
    for kind, v, T in pre:
        if kind == "->":
            k += 1
            hyps.append((f"h{k}", T))
    hyps += list(extra)                       # (proof text, fact) from an earlier round
    gheads = {head(concl)} | {head(T) for _, T in hyps}
    seen = {show(T) for _, T in hyps}
    out = []
    for d in library.theorems():
        if d.index >= limit:
            continue
        try:
            L = parse(d.header.strip()[1:].strip())
        except Exception:
            continue
        lpre, lc = strip(L)
        prem = [T for kind, _, T in lpre if kind == "->"]
        if not prem or any(kind == "->" and False for kind, _, _ in lpre):
            continue
        lvars = {v for kind, v, _ in lpre if kind == "forall"}
        if any(kind == "forall" and T == "Prop" for kind, _, T in lpre):
            continue                          # generic logic over propositions: skip
        # each premise to a hypothesis with the same head symbol; a bounded search
        cands = []
        for P in prem:
            hp = key(P)
            if hp is None or hp in lvars:
                cands = None
                break
            cands.append([(n, T) for n, T in hyps if key(T) == hp])
        if cands is None or any(not c for c in cands):
            continue
        budget = [200]

        def go(i, s, used):
            if i == len(prem):
                yield s, used
                return
            for name, T in cands[i]:
                budget[0] -= 1
                if budget[0] < 0:
                    return
                s2 = _alpha_match(prem[i], T, lvars, s)
                if s2 is not None:
                    yield from go(i + 1, s2, used + [name])
        per = 0
        for s, used in go(0, {}, []):
            if any(v not in s for v in lvars):
                continue                      # a variable the premises do not fix
            fact = subst(lc, s)
            txt = show(fact)
            if txt in seen:
                continue
            seen.add(txt)
            args, ui = [], 0
            for kind, v, _ in lpre:
                if kind == "forall":
                    args.append(show(s[v]))
                else:
                    args.append(used[ui])
                    ui += 1
            out.append((fact, f"({d.name} {' '.join(args)})", relevance(fact, concl)))
            per += 1
            if per >= 5:
                break
    out.sort(key=lambda x: -x[2])
    return [(f, p) for f, p, _ in out[:max_facts]]


_IDF = {}


def _consts(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, str):
        acc.add(t)
    elif t[0] in ("forall", "fun"):
        _consts(t[2], acc)
        _consts(t[3], acc)
    else:
        for x in t[1:]:
            _consts(x, acc)
    return acc


def relevance(fact, concl) -> float:
    """Rare library constants the fact shares with the goal's conclusion (idf-weighted)."""
    import math
    if not _IDF:
        from collections import Counter
        df = Counter()
        for d in library.theorems():
            try:
                df.update(_consts(parse(d.header.strip()[1:].strip())))
            except Exception:
                pass
        n = len(library.theorems())
        _IDF.update({c: math.log(n / (1 + k)) for c, k in df.items()})
    names = library.index_of()
    shared = {c for c in _consts(fact) & _consts(concl) if c in names}
    return sum(_IDF.get(c, 0) for c in shared)


def prove_forward(statement: str, limit: int, fuel: int = 1000, n_facts: int = 4, **kw) -> dict:
    """Add forward facts as extra hypotheses, prove that with the prover, and build a Lean tactic
    proof: intro everything, then the prover's term applied to the arguments and the facts' proofs."""
    from fresh import strip, build, show
    t = parse(statement.strip().lstrip(":").strip())
    from fresh import strip as _strip, subst as _subst
    _pre, _c = _strip(t)
    r1 = forward_facts(t, limit, max_facts=300)
    r2 = forward_facts(t, limit, max_facts=300, extra=[(p, f) for f, p in r1])
    # closing facts: with the hypotheses, the fact fills the one premise of a theorem that
    # concludes the goal that no hypothesis fills.  That theorem then goes first in the hints.
    hyps = [T for k, _, T in _pre if k == "->"]
    pool, seen = [], set()
    for f, p in r1 + r2:
        if show(f) not in seen:
            seen.add(show(f))
            pool.append((f, p))
    closers = []                                   # (fact, proof, theorem)
    for d in library.theorems():
        if d.index >= limit:
            continue
        try:
            lpre, lc = _strip(parse(d.header.strip()[1:].strip()))
        except Exception:
            continue
        lv = {v for k, v, _ in lpre if k == "forall"}
        m = _alpha_match(lc, _c, lv, {})
        if m is None:
            continue
        rest = lv - set(m)
        prem = [_subst(T, m) for k, _, T in lpre if k == "->"]
        open_ = [P for P in prem if not any(_alpha_match(P, H, rest, {}) is not None for H in hyps)]
        if len(open_) != 1:
            continue
        for f, p in pool:
            if _alpha_match(open_[0], f, rest, {}) is not None:
                closers.append((f, p, d.name))
    facts, lemmas, seen = [], [], set()
    for f, p, n in closers:
        if show(f) not in seen and len(facts) < n_facts:
            seen.add(show(f))
            facts.append((f, p))
            lemmas.append(n)
    kw["first_hints"] = tuple(dict.fromkeys(lemmas))
    if not facts:
        return {"status": "no facts", "goals": 0, "seconds": 0.0}
    pre, concl = strip(t)
    new = build(pre + [("->", None, f) for f, _ in facts], concl)
    r = prove(" : " + show(new), limit, fuel, **kw)
    r["facts"] = len(facts)
    if r.get("lean"):
        names, k = [], 0
        for kind, v, _ in pre:
            if kind == "forall":
                names.append(v)
            else:
                k += 1
                names.append(f"h{k}")
        args = " ".join(names + [p for _, p in facts])
        r["lean"] = f"intro {' '.join(names)}; exact ({r['lean']}) {args}"
        r["tactic"] = True
    return r


def solve(statement: str, limit: int, fuel: int = 1000) -> dict:
    """The strategies in turn, first proof wins: forward facts that close the goal with one more
    library theorem (that theorem first in the hints, widened 1, 3, 8, 12, 20); no hints;
    automatic hints from the statement, widened."""
    t0, tried = time.time(), []
    for name, run in (("forward+hints", lambda: prove_forward(statement, limit, fuel, n_hints=20)),
                      ("plain", lambda: prove(statement, limit, fuel)),
                      ("hints", lambda: prove(statement, limit, fuel, n_hints=20))):
        r = run()
        tried.append(f"{name}:{r['status']}")
        if r.get("lean"):
            r.update(strategy=name, tried=tried, seconds=round(time.time() - t0, 1))
            return r
    return {"status": "failed", "goals": None, "tried": tried, "seconds": round(time.time() - t0, 1)}


if __name__ == "__main__":
    import argparse
    import json
    from fpbench import lean_check
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--first", type=int, default=10)
    ap.add_argument("--skip", type=int, default=0)
    ap.add_argument("--fuel", type=int, default=1000)
    ap.add_argument("--out", default="")
    ap.add_argument("--hints", type=int, default=0, help="automatic hints (0 = none)")
    a = ap.parse_args()
    idx = library.index_of()
    rows = [json.loads(l) for l in open(a.file)][a.skip:a.first]
    out = open(a.out, "a") if a.out else None
    for x in rows:
        limit = idx[x["after"]] + 1
        r = solve(x["statement"], limit, a.fuel)
        if "lean" in r:
            v = lean_check.check(x["statement"], r["lean"] if r.get("tactic") else "exact " + r["lean"], limit)
            r["kernel"] = v.reason
        rec = {"name": x["name"], **{k: v for k, v in r.items() if k != "lean"}}
        print(json.dumps(rec), flush=True)
        if out:
            out.write(json.dumps({**rec, "lean": r.get("lean")}) + "\n")
            out.flush()
