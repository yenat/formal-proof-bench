"""Agents that answer with proofs found by a MeTTa backward-chaining prover.

    [agents.metta]
    connect = { python = "metta_agent:MeTTa", cwd = "agents" }
    [agents.metta-llm]
    connect = { python = "metta_agent:MeTTaThenLLM", cwd = "agents" }

The prover runs offline over the library; its proofs, translated to Lean terms, are read from the
JSON Lines file in FPBENCH_METTA_PROOFS ({"name": theorem, "lean": term}).  For a theorem it has a
proof of, the agent replies `exact <term>`; otherwise MeTTa gives up and MeTTaThenLLM hands the
episode to the LLM agent (llm_agent.py).
"""
from __future__ import annotations

import json
import os
import re

from llm_agent import LLM

_NAME = re.compile(r"theorem (\S+)\s*:")


def _load() -> dict[str, str]:
    path = os.environ.get("FPBENCH_METTA_PROOFS", "")
    if not path:
        raise RuntimeError("set FPBENCH_METTA_PROOFS to the file of the prover's proofs")
    with open(path, encoding="utf-8") as f:
        return {r["name"]: r["lean"] for r in map(json.loads, f) if r.get("lean")}


class MeTTa:
    def __init__(self, **options):
        self.proofs = _load()
        self.tried = False

    def _first(self, message: dict) -> str | None:
        m = _NAME.search(message.get("text") or "")
        return self.proofs.get(m.group(1)) if m else None

    def act(self, message: dict) -> dict:
        kind = message.get("kind")
        if kind in ("end", None):
            self.tried = False
            return {}
        if not message.get("expects_reply"):
            return {}
        if not self.tried:
            self.tried = True
            term = self._first(message)
            if term:
                return {"reply": f"exact {term}", "trace": [{"kind": "tool", "name": "metta", "found": True}]}
        return {"reply": "give up", "trace": [{"kind": "tool", "name": "metta", "found": False}]}


_TASK = re.compile(r"theorem \S+( : .*?)\n\nYou may use the (\d+) library declarations", re.S)


class MeTTaLive:
    """Runs the prover live on the statement it is given (metta_live.py): nothing precomputed, so
    it works on theorems never seen before.  One proof attempt; gives up if the prover fails."""

    def __init__(self, fuel: int = 1000, **options):
        self.fuel = int(fuel)
        self.tried = False

    def act(self, message: dict) -> dict:
        kind = message.get("kind")
        if kind in ("end", None):
            self.tried = False
            return {}
        if not message.get("expects_reply"):
            return {}
        if not self.tried:
            self.tried = True
            m = _TASK.search(message.get("text") or "")
            if m:
                from metta_live import solve
                r = solve(m.group(1), int(m.group(2)), self.fuel)
                ev = {"kind": "tool", "name": "metta", "status": r["status"], "tried": r.get("tried"),
                      "seconds": r["seconds"]}
                if r.get("lean"):
                    reply = r["lean"] if r.get("tactic") else f"exact {r['lean']}"
                    return {"reply": reply, "trace": [ev]}
                return {"reply": "give up", "trace": [ev]}
        return {"reply": "give up", "trace": [{"kind": "tool", "name": "metta"}]}


class MeTTaThenLLM(LLM):
    def __init__(self, **options):
        super().__init__(**options)
        self.proofs = _load()
        self.used_metta = False

    def act(self, message: dict) -> dict:
        kind = message.get("kind")
        if kind in ("end", None):
            self.used_metta = False
        elif message.get("expects_reply") and not self.used_metta:
            self.used_metta = True
            m = _NAME.search(message.get("text") or "")
            term = self.proofs.get(m.group(1)) if m else None
            if term:
                self._add("user", message.get("text") or "")
                self._add("assistant", f"exact {term}")
                return {"reply": f"exact {term}", "trace": [{"kind": "tool", "name": "metta", "found": True}]}
        return super().act(message)
