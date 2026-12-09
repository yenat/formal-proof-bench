"""A model-only agent for the omegaeval harness: any OpenAI-compatible chat API, no tools.

    [agents.llm]
    label = "LLM, no tools"
    connect = { python = "llm_agent:LLM", cwd = "agents" }

Reads LLM_API_KEY, LLM_BASE_URL (ending before /chat/completions) and LLM_MODEL from the
environment.  The conversation lasts one episode.  Token usage is reported with every reply.
"""
from __future__ import annotations

import json
import os
import re
import sys
import time
import urllib.request

SYSTEM = ("You are proving one theorem in Lean 4 for a benchmark. Each of your replies must be exactly one "
          "of: a Lean tactic proof (the text after `:= by`, in a ```lean block), `search WORDS`, or "
          "`show NAME`. No explanation outside the block. Use search and show to find the earlier "
          "declarations you need; the library is not Mathlib, so use only names you have seen.")


class LLM:
    def __init__(self, model: str | None = None, max_tokens: int = 8000, **options):
        self.model = model or os.environ.get("LLM_MODEL", "")
        self.base = os.environ.get("LLM_BASE_URL", "").rstrip("/")
        self.key = os.environ.get("LLM_API_KEY", "")
        self.max_tokens = max_tokens
        self.system = SYSTEM
        self.turns: list[dict] = []

    def act(self, message: dict) -> dict:
        kind = message.get("kind")
        if kind == "brief" and message.get("instructions"):
            self.system = f"{SYSTEM}\n\n{message['instructions']}"
        if kind in ("end", None):
            self.turns = []
            return {}
        self._add("user", message.get("text") or "")
        if not message.get("expects_reply"):
            return {}
        trace = []
        for _ in range(3):
            reply, usage, stop = self._complete()
            trace.append({"kind": "llm", "provider": "openai-compatible", "model": self.model, "finish_reason": stop,
                          "input_tokens": usage.get("prompt_tokens", 0),
                          "output_tokens": usage.get("completion_tokens", 0)})
            if reply:
                break
            # the model spent its whole budget thinking: ask again, briefly
            self._add("user", "Your reply was empty (cut off while thinking). Reply now with only one action.")
        if not reply:
            reply = "give up"
        self._add("assistant", reply)
        return {"reply": reply, "trace": trace}

    def _add(self, role: str, text: str) -> None:
        if self.turns and self.turns[-1]["role"] == role:
            self.turns[-1]["content"] += "\n\n" + text
        else:
            self.turns.append({"role": role, "content": text})

    def _complete(self) -> tuple[str, dict, str]:
        if not (self.key and self.base and self.model):
            raise RuntimeError("set LLM_API_KEY, LLM_BASE_URL and LLM_MODEL in the harness's environment")
        body = {"model": self.model, "max_tokens": self.max_tokens,
                "messages": [{"role": "system", "content": self.system}] + self.turns}
        for attempt in range(4):
            try:
                req = urllib.request.Request(f"{self.base}/chat/completions", data=json.dumps(body).encode(),
                                             method="POST", headers={"Authorization": f"Bearer {self.key}",
                                                                     "Content-Type": "application/json"})
                with urllib.request.urlopen(req, timeout=300) as resp:
                    data = json.loads(resp.read())
                break
            except Exception:
                if attempt == 3:
                    raise
                time.sleep(5 * (attempt + 1))
        choice = data["choices"][0]
        text = choice["message"].get("content") or ""
        text = re.sub(r"<think>.*?</think>", "", text, flags=re.S).strip()
        return text, data.get("usage") or {}, choice.get("finish_reason") or ""


if __name__ == "__main__":                        # command transport: JSON Lines on stdin and stdout
    agent = LLM()
    for line in sys.stdin:
        if line.strip():
            print(json.dumps(agent.act(json.loads(line))), flush=True)
