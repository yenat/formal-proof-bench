"""Generate fresh theorems over the Megalodon library: statements that appear
nowhere in the library, each with a proof built while generating it.

    python tools/fresh.py --out PRIVATE/candidates.jsonl [--max 400] [--seed 0]

A *chain* joins two library theorems.  A says  forall xs, H1 -> .. -> C  and B
has a premise P that C is an instance of:  forall ys, P1 -> .. P .. -> D.
The fresh theorem is

    forall xs (and B's variables C does not fix), H1 -> .. -> (B's other premises) -> D

proved by applying B with A's conclusion for P.  Candidates are written with
their proof for checking (tools/validate.py); only kernel-checked ones are
kept, and the file stays private.
"""
from __future__ import annotations

import argparse
import json
import random
import re
import sys
from collections import defaultdict

sys.path.insert(0, __file__.rsplit("/tools/", 1)[0])
from fpbench import library  # noqa: E402

# -- Lean text <-> terms ----------------------------------------------------------
# A term is a name (str), or ["forall", v, T, B], ["fun", v, T, B], ["->", A, B],
# ["app", f, a].

_TOK = re.compile(r"\(|\)|=>|->|,|:|[^\s(),:]+")


def parse(text: str):
    toks = [t for t in _TOK.findall(text)]
    pos = 0

    def expr():
        nonlocal pos
        items = []
        while pos < len(toks) and toks[pos] not in (")", ",", "=>"):
            if toks[pos] == "(":
                pos += 1
                items.append(group())
            elif toks[pos] == "->":
                pos += 1
                rhs = expr()
                return ["->", fold(items), rhs]
            else:
                items.append(toks[pos])
                pos += 1
        return fold(items)

    def group():
        nonlocal pos
        if toks[pos] in ("forall", "fun"):
            kw, v = toks[pos], toks[pos + 1]
            assert toks[pos + 2] == ":"
            pos += 3
            T = expr()
            assert toks[pos] in (",", "=>"), toks[pos:pos + 5]
            pos += 1
            B = expr()
            assert toks[pos] == ")"
            pos += 1
            return [kw, v, T, B]
        e = expr()
        assert toks[pos] == ")", toks[pos:pos + 5]
        pos += 1
        return e

    def fold(items):
        assert items, toks[max(0, pos - 5):pos + 5]
        out = items[0]
        for a in items[1:]:
            out = ["app", out, a]
        return out

    t = expr()
    assert pos == len(toks), toks[pos:pos + 5]
    return t


def show(t) -> str:
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "forall":
        return f"(forall {t[1]} : {show(t[2])}, {show(t[3])})"
    if k == "fun":
        return f"(fun {t[1]} : {show(t[2])} => {show(t[3])})"
    if k == "->":
        return f"({show(t[1])} -> {show(t[2])})"
    return f"({show(t[1])} {show(t[2])})"


def rename(t, f):
    """Rename every binder (and its occurrences) by f; free names unchanged."""
    def go(t, env):
        if isinstance(t, str):
            return env.get(t, t)
        if t[0] in ("forall", "fun"):
            v2 = f(t[1])
            return [t[0], v2, go(t[2], env), go(t[3], {**env, t[1]: v2})]
        return [t[0]] + [go(x, env) for x in t[1:]]
    return go(t, {})


def subst(t, s):
    if isinstance(t, str):
        return s.get(t, t)
    if t[0] in ("forall", "fun"):
        s2 = {k: v for k, v in s.items() if k != t[1]}
        return [t[0], t[1], subst(t[2], s), subst(t[3], s2)]
    return [t[0]] + [subst(x, s) for x in t[1:]]


def strip(t):
    """Prefix [(kind, name or None, type)] and conclusion."""
    pre = []
    while isinstance(t, list) and t[0] in ("forall", "->"):
        if t[0] == "forall":
            pre.append(("forall", t[1], t[2]))
            t = t[3]
        else:
            pre.append(("->", None, t[1]))
            t = t[2]
    return pre, t


def build(pre, concl):
    for k, v, T in reversed(pre):
        concl = ["forall", v, T, concl] if k == "forall" else ["->", T, concl]
    return concl


def free(t, bound=frozenset()):
    if isinstance(t, str):
        return set() if t in bound else {t}
    if t[0] in ("forall", "fun"):
        return free(t[2], bound) | free(t[3], bound | {t[1]})
    return set().union(*(free(x, bound) for x in t[1:]))


def match(p, t, pvars, s):
    """One-way first-order match of pattern p (variables pvars) against t."""
    if isinstance(p, str) and p in pvars:
        if p in s:
            return s if s[p] == t else None
        s = dict(s)
        s[p] = t
        return s
    if isinstance(p, str) or isinstance(t, str):
        return s if p == t else None
    if p[0] != t[0] or len(p) != len(t):
        return None
    if p[0] in ("forall", "fun"):
        return None                     # binders inside premises: not matched (kept simple)
    for a, b in zip(p[1:], t[1:]):
        s = match(a, b, pvars, s)
        if s is None:
            return None
    return s


def canon(t) -> str:
    n = {}

    def go(t, env):
        if isinstance(t, str):
            return env.get(t, t)
        if t[0] in ("forall", "fun"):
            v = f"B{len(n)}"
            n[len(n)] = v
            return [t[0], v, go(t[2], env), go(t[3], {**env, t[1]: v})]
        return [t[0]] + [go(x, env) for x in t[1:]]
    return show(go(t, {}))


# -- chains -------------------------------------------------------------------------

def head(t):
    while isinstance(t, list) and t[0] == "app":
        t = t[1]
    return t


def chains(thms, rng, max_out, sources=None, per_b=2):
    """Join an A (a library theorem, or an earlier chain: then its proof term)
    with a library theorem B, at most once per A and per_b times per B."""
    stmts = {d.name: parse(d.header.strip()[1:].strip()) for d in thms}
    index = {d.name: d.index for d in thms}
    library_canon = {canon(t) for t in stmts.values()}
    by_head = defaultdict(list)          # premise head symbol -> [(B, j)]
    for b, sb in stmts.items():
        pre, _ = strip(sb)
        for j, (k, _, T) in enumerate(pre):
            if k == "->" and isinstance(head(T), str) and head(T) in index or (
                    k == "->" and isinstance(head(T), str) and head(T) in library.index_of()):
                by_head[head(T)].append((b, j))
    if sources is None:
        sources = [{"stmt": stmts[n], "proof": n, "after": index[n], "from": [n]} for n in stmts]
    sources = list(sources)
    rng.shuffle(sources)
    out, seen, used_b = [], set(), defaultdict(int)
    for src in sources:
        A = rename(src["stmt"], lambda v: "a" + v)
        preA, C = strip(A)
        if not any(k == "->" for k, _, _ in preA):
            continue                                     # A needs a premise: else this is just an instance
        cands = by_head.get(head(C), [])[:]
        rng.shuffle(cands)
        for b, j in cands:
            if b in src["from"] or used_b[b] >= per_b:
                continue
            B = rename(stmts[b], lambda v: "b" + v)
            preB, D = strip(B)
            bvars = [v for k, v, _ in preB if k == "forall"]
            s = match(preB[j][2], C, set(bvars), {})
            if s is None:
                continue
            keep = [(k, v, T) for k, v, T in preB if k == "forall" and v not in s]
            others = [(k, v, subst(T, s)) for i, (k, v, T) in enumerate(preB) if k == "->" and i != j]
            stmt = build(preA + [(k, v, subst(T, s)) for k, v, T in keep] + others, subst(D, s))
            c = canon(stmt)
            if c in library_canon or c in seen:
                continue
            # proof: fun (A's binders) (kept) (other premises) => B args, premise j := A's proof applied
            lam, a_proof = [], src["proof"] if isinstance(src["proof"], list) else src["proof"]
            for i, (k, v, T) in enumerate(preA):
                nm = v if k == "forall" else f"ha{i}"
                lam.append((nm, T))
                a_proof = ["app", a_proof, nm]
            for k, v, T in keep:
                lam.append((v, subst(T, s)))
            other = {}
            for i, (k, v, T) in enumerate(preB):
                if k == "->" and i != j:
                    other[i] = f"hb{i}"
                    lam.append((other[i], subst(T, s)))
            body = b
            for i, (k, v, T) in enumerate(preB):
                body = ["app", body, s.get(v, v) if k == "forall" else (a_proof if i == j else other[i])]
            proof = body
            for nm, T in reversed(lam):
                proof = ["fun", nm, T, proof]
            if len(show(stmt)) > 700:
                continue
            seen.add(c)
            used_b[b] += 1
            out.append({"stmt": stmt, "proof": proof, "after": max(src["after"], index[b]),
                        "from": src["from"] + [b]})
            if len(out) >= max_out:
                return out
            break
    return out


def tidy(t):
    """Binders renamed x1, x2, ... in order: no trace of the source lemmas' names."""
    n = [0]

    def f(_):
        n[0] += 1
        return f"x{n[0]}"
    return rename(t, f)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--max", type=int, default=300, help="chains of each length")
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    thms = library.theorems()
    by_index = {d.index: d.name for d in library.load()}
    rng = random.Random(a.seed)
    one = chains(thms, rng, a.max)
    two = chains(thms, rng, a.max, sources=one)
    rows = []
    for steps, group in ((1, one), (2, two)):
        for r in group:
            rows.append({"statement": " : " + show(tidy(r["stmt"])), "after": by_index[r["after"]],
                         "proof": show(tidy(r["proof"])), "kind": f"chain{steps}", "from": r["from"]})
    rng.shuffle(rows)
    for i, r in enumerate(rows, 1):
        r["name"] = f"fresh_{i:04d}"
    with open(a.out, "w", encoding="utf-8") as f:
        f.writelines(json.dumps(r) + "\n" for r in rows)
    print(len(one), "one-step and", len(two), "two-step chains ->", a.out)


if __name__ == "__main__":
    main()
