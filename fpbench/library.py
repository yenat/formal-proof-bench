"""The Megalodon library in Lean 4, read in source order.

fpbench/data/lean/MegLib.lean is the output of the megalodon-lean4 translator,
machine-checked by Lean: 21 axioms,
140 definitions and 999 theorems, one declaration per line, each stated only
in terms of the declarations above it.  A theorem may be proved from the
declarations before it, never from itself or anything after it.
"""
from __future__ import annotations

import hashlib
import os
import re
from dataclasses import dataclass
from functools import lru_cache

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "lean")
MEGLIB = os.path.join(DATA, "MegLib.lean")
BRIDGE = os.path.join(DATA, "Bridge.lean")

# Lemmas of Bridge.lean, proved there from the definitions of the logical
# connectives: allowed in every proof.
BRIDGE_LEMMAS = ("b_True", "b_False", "b_not", "b_and", "b_or", "b_iff", "b_eq", "b_neq", "b_ex")

_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|axiom|def)\s+(\S+)(.*)$")


@dataclass(frozen=True)
class Decl:
    index: int          # position in the library, from 0
    kind: str           # theorem | axiom | def
    name: str
    header: str         # the text after the name, up to the proof: " : TYPE" or " (T : Type) : TYPE := BODY" for a def
    proof: str | None   # a theorem's proof term (privileged: the oracle's answer)

    def statement(self) -> str:
        """What an agent may see: the declaration without a theorem's proof."""
        return f"{self.kind} {self.name}{self.header}"


@lru_cache(maxsize=None)
def load(path: str = MEGLIB) -> tuple[Decl, ...]:
    out = []
    for line in open(path, encoding="utf-8"):
        m = _DECL.match(line.rstrip("\n"))
        if not m:
            continue
        kind, name, rest = m.groups()
        proof = None
        if kind == "theorem":
            rest, _, proof = rest.partition(" := ")
        out.append(Decl(len(out), kind, name, rest, proof))
    return tuple(out)


@lru_cache(maxsize=None)
def index_of(path: str = MEGLIB) -> dict[str, int]:
    return {d.name: d.index for d in load(path)}


@lru_cache(maxsize=None)
def theorems(path: str = MEGLIB) -> tuple[Decl, ...]:
    return tuple(d for d in load(path) if d.kind == "theorem")


def file_hash(*paths: str) -> str:
    h = hashlib.sha256()
    for p in paths:
        with open(p, "rb") as f:
            h.update(f.read())
    return h.hexdigest()
