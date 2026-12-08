"""Statements and proof terms between the s-expression form (binders named by
depth, _bk; `->` binds a level for its codomain) and the library's Lean text."""
import re

from fpbench import library


def lean_name(c, names):
    if c in names:
        return c
    if c.startswith("meg_") and c[4:] in names:
        return c[4:]
    return c


def to_lean(t, names, d=0, env=None, ctr=None):
    """s-expression (nested lists) -> Lean text, fully parenthesised as in the library.
    Every binder gets its own name, as in the library."""
    env = env or {}
    ctr = ctr if ctr is not None else [0]
    def fresh():
        ctr[0] += 1
        return f"v{ctr[0]}"
    if isinstance(t, str):
        return env.get(t, lean_name(t, names))
    h = t[0]
    if h == "∀":
        v, A = t[1][1], t[1][2]
        x = fresh()
        return f"(forall {x} : {to_lean(A, names, d, env, ctr)}, {to_lean(t[2], names, d + 1, {**env, v: x}, ctr)})"
    if h == "λ":
        v, A = t[1][1], t[1][2]
        x = fresh()
        return f"(fun {x} : {to_lean(A, names, d, env, ctr)} => {to_lean(t[2], names, d + 1, {**env, v: x}, ctr)})"
    if h == "->":
        return f"({to_lean(t[1], names, d, env, ctr)} -> {to_lean(t[2], names, d + 1, env, ctr)})"
    out = to_lean(h, names, d, env, ctr)
    for a in t[1:]:
        out = f"({out} {to_lean(a, names, d, env, ctr)})"
    return out


_BIND = re.compile(r"\b(forall|fun)\s+([A-Za-z_][\w']*)\s*:")


def canon(text):
    """Lean text with binders renamed in order of appearance (alpha-equivalence)."""
    names = {}
    for m in _BIND.finditer(text):
        names.setdefault(m.group(2), f"B{len(names)}")
    return re.sub(r"\b[A-Za-z_][\w']*\b", lambda m: names.get(m.group(0), m.group(0)), text)
