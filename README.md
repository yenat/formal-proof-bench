# formal-proof-bench

Formal theorem-proving benchmarks for the **omegaeval** harness
(agi-benchmarking-suite). A proof earns credit only when a proof checker accepts
it, so scoring is deterministic and needs no judge model.

| Benchmark id | What the agent proves | Checker | Status |
| --- | --- | --- | --- |
| `megalodon` | the 999 theorems of the Megalodon library, in Lean 4, each from the declarations before it | Lean 4 kernel + guard | v0.1 |
| (planned) | theorems of an unpublished formal system | to be decided | design stage |

## Steps

### 1. Install the requirements

- Python 3.11 or later.
- Lean 4 **v4.34.0**, with `lean` on `PATH` (or its full path in the variable
  `FPBENCH_LEAN`).
- The omegaeval harness, from its repository:

  ```bash
  pip install git+<HARNESS_REPO_URL>
  ```

### 2. Install this benchmark

```bash
git clone <THIS_REPO_URL> formal-proof-bench
cd formal-proof-bench
pip install -e .
```

This registers the benchmark id `megalodon` with omegaeval. Check that it is
listed:

```bash
omegaeval benchmarks
```

### 3. Compile the library (once, about 4 minutes)

```bash
python -m fpbench.build
```

The compiled library goes to `~/.cache/formal-proof-bench/lean`. To use another
folder, pass `--out DIR` and set `FPBENCH_LEAN_LIB=DIR` when running.

### 4. Check the installation

```bash
omegaeval conform megalodon                       # the harness's 9 adapter checks
pytest tests                                      # the proof checker's tests
omegaeval baseline oracle megalodon --seeds 1-50  # library proofs: all should be credited
omegaeval baseline random megalodon --seeds 1-3   # a non-answer: never credited
```

### 5. Run an agent

Connect the agent to the harness (see the harness's guide), then:

```bash
omegaeval run <agent> megalodon --seeds 1-50                 # the 50-theorem sample
omegaeval run <agent> megalodon --task public --seeds 1-999  # all 999 theorems
```

Two example agents are in `agents/`:

- `llm_agent.py`: any OpenAI-compatible chat model, no tools (reads
  `LLM_API_KEY`, `LLM_BASE_URL` and `LLM_MODEL` from the environment).
- `metta_agent.py`: a MeTTa backward-chaining prover. `MeTTa` answers with
  proofs found offline (file in `FPBENCH_METTA_PROOFS`); `MeTTaLive` runs the
  prover live on the statement it is given (`metta_live.py`; needs the prover
  in `PROVER_DIR` and PeTTa in `PETTA`); `MeTTaThenLLM` hands theorems the
  prover did not prove to the LLM agent.

```toml
[agents.llm]
kind = "other"
connect = { python = "llm_agent:LLM", cwd = "agents" }
```

### 6. Read the results

Each episode is recorded by the harness with its utility (1 = proved, 0 = not)
and its metrics:
- proof attempts, searches and kernel seconds;
- the last verdict;
- the library constants the credited proof cites.

The verified proof rate is the share of episodes with utility 1. Export a run
with `omegaeval export megalodon --html report.html`.

## `megalodon`: Megalodon theorems in Lean 4

### What is proved

The library is the Megalodon corpus `100thms_12.mg`, translated to Lean 4 by
the megalodon-lean4 translator. The translator's output is machine-checked
against Megalodon's own content hashes. The library holds 1160 declarations in a
fixed order: 21 axioms, 140 definitions and 999 theorems
(`fpbench/data/lean/MegLib.lean`). Every declaration is stated only in terms of
the ones above it.

One episode is one theorem. The agent sees the theorem's Lean statement and may
use only:

- the library declarations **before** it;
- the bridge lemmas `b_True` … `b_ex` (`fpbench/data/lean/Bridge.lean`), which
  state Megalodon's connectives as Lean's and are proved there from their
  definitions;
- Lean's core.

### How the agent replies

Each reply is one of:

| Reply | Effect |
| --- | --- |
| a Lean tactic proof, optionally in a ` ```lean ` block | checked by Lean (a *proof attempt*) |
| `search WORDS` | lists the earlier declarations whose name or statement contains every word (15 at most) |
| `show NAME` | shows one earlier declaration in full; a theorem is shown without its proof |
| `give up` | ends the episode unproved |

The harness may join a reply onto one line before the benchmark sees it, so
agents should separate tactics with `;` (or give a term with `exact`). A
rejected proof is answered with Lean's error, including the open goals.

### Budget

| Resource | Limit |
| --- | --- |
| replies per theorem | 25 |
| proof attempts per theorem | 8 |
| Lean work per attempt | 400,000 heartbeats (Lean's deterministic measure of elaboration work) |
| tools | only the agent's `send`, `remember`, `query`, `pin`, `episodes` and `metta` skills; any other skill (web search, shell, files) voids the episode |

### What counts as a valid proof

A proof attempt is credited only if **all** of these hold:

1. Lean compiles it within the heartbeat budget, with no error.
2. The proved statement is the stated one, compared as Lean expressions.
3. Every library constant the proof uses comes strictly **before** the target,
   or is a bridge lemma. This is followed through every auxiliary declaration
   the tactics generate. The compiled library contains all 999 theorems, so this
   check is what stops a proof citing the target or anything after it.
4. The proof rests on no axiom beyond the library's 21 and Lean's `propext`,
   `Classical.choice` and `Quot.sound`. So there is no `sorry`, no
   `native_decide` and no axiom of the proof's own.

To keep the attempt from influencing its own verdict, the check runs as two
separate Lean processes:

- Lean first compiles the attempt on its own.
- A separate guard file imports the compiled attempt and checks rules 2–4.
- The guard tags its report with a random value the attempt never sees, and
  only the guard's output is read.

Before Lean runs, the attempt text is refused if it contains anything that could
act outside a tactic proof: a command (`#eval`, `axiom`, `theorem`, `end`, …),
metaprogramming (`run_tac`, `elab`, `Lean.`, `IO.`, …) or an option
(`set_option`, which could lift the budget). `fpbench/lean_check.py` has the
full list, and `tests/test_checker.py` holds the honest and cheating attempts
the checker is tested against.

### Score

- **Per episode:** utility 1 if a proof was credited, else 0.
- **Per run:** the verified proof rate over the theorems, with the resources
  used.

### Tasks

| Task | Theorems | Seed n |
| --- | --- | --- |
| `sample` (default) | 50, every 20th theorem | the n-th of those |
| `public` | all 999 | the n-th theorem in library order |
| `fresh` | theorems never published, scored apart (see below) | the n-th of the private file |

### Reference agents (measured)

| Agent | `sample` (50 theorems) |
| --- | --- |
| oracle: replies with the library's own proof | 50 / 50 |
| random: replies "I don't know" | 0 (tested on seeds 1–3) |
| MeTTa backward chainer, proofs found offline and translated to Lean | 17 / 50 (291 / 999 on `public`) |

### First agent runs (measured through the harness)

All agents on the same theorems: the 50 of the `sample` task and the first 10 of
the `fresh` task.

| Agent | `sample` (50) | `fresh` (10) |
| --- | --- | --- |
| LLM, no tools (deepseek-v4-flash) | 21 / 50 | 8 / 10 |
| MeTTa backward chainer | 17 / 50 (proofs found offline) | 7 / 10 (run live) |

Counted together (a theorem proved by at least one of the two): 23 / 50 on
`sample`, because each proves a few the other does not; 8 / 10 on `fresh`, because
every fresh theorem MeTTa proves, the LLM proves too.

Resources of the LLM: on `sample`, 129 proof attempts, 103 s of Lean time, 4.2 M
input and 1.1 M output tokens; on `fresh`, 32 attempts, 27 s of Lean time, 1.2 M
input and 0.3 M output tokens. Two `sample` episodes ended because the model
service did not answer in time. The MeTTa prover's 291 offline proofs of
`public` theorems were all accepted by the same checker. On `fresh` it runs live
(`agents/metta_live.py`), using only the statement and the declarations before it:

1. **Forward facts.** Earlier library theorems are applied to the theorem's
   hypotheses (two rounds). A fact is kept only if, together with the hypotheses,
   it fills all premises of one more library theorem that concludes the goal.
2. **MeTTa proves the rest.** The statement, with the kept fact as an extra
   hypothesis, is converted to MeTTa and proved by the backward chainer, with that
   closing theorem first in its hints (hint lists widened 1, 3, 8, 12, 20). If this
   fails, it tries without hints and then with hints from the statement alone.
3. **Back to Lean.** The proof is converted to a Lean proof that includes the
   forward step, and the benchmark's checker verifies it.

The forward step was the fix: the chainer proved each step of a chain on its own,
but with a long hint list it ran out of budget before joining them (1 / 10 without it).

What the runs show:
- The LLM proves a higher share of the fresh theorems (8 / 10) than of the published
  ones (21 / 50), so its score does not come from remembered proofs. The current fresh
  set, chains of two or three library theorems, is too easy for it; a harder generator
  is planned.
- The MeTTa prover, run live, proves 7 of the 10 fresh theorems, close to the LLM's 8,
  with no model and no tokens. Its misses need longer chains than one forward step.
- The agents are complementary on `sample`: each proves theorems the other does not.
- Later theorems are much harder: on `sample` theorems 1-20 the LLM proves 13 and MeTTa
  12; on theorems 21-50, 8 and 5.
- No rejected LLM attempt cited a forbidden declaration or axiom; the failures are Lean
  errors, most often a wrong `intro`.

`omegaeval conform megalodon` passes all 9 adapter checks.

### The fresh set

The public theorems and their proofs are published, so a model may have seen
them. The `fresh` task measures generalization on theorems that were never
published. They are stated in the same library and checked by the same rules,
and the file is kept private: it is never committed to this repository. Point
the benchmark at it in `omegaeval.toml`:

```toml
[environments.megalodon.options]
fresh_path = "/private/megalodon_fresh.jsonl"
```

Each line has:
- `name`;
- `statement`: the Lean text after the name, e.g. ` : (forall x : set, ...)`;
- `after`: the library declaration the theorem follows (it may use that one and
  everything before it);
- `proof` (optional): a proof, for the oracle.

#### How the fresh theorems are made

`tools/fresh.py` generates statements that appear nowhere in the library, each
together with a proof:

- **One-step chain.** Theorem A says "for all xs, H1 → … → C". C is an instance
  of a premise P of theorem B. The fresh theorem states A's premises, plus B's
  other premises, and concludes B's conclusion. It is proved by applying B, with
  A's conclusion standing for P.
- **Two-step chain.** A one-step chain joined to a third theorem the same way.

Statements identical to a library statement (up to renaming of bound variables)
are dropped. Each statement gets a neutral name (`fresh_0001`, …) and variables
`x1, x2, …`, so nothing the agent sees names the theorems it was built from.

`tools/validate.py` then checks every generated proof with the benchmark's own
checker, under the same rules as an agent's proof. Only accepted theorems are
kept. Each theorem's `after` is the later of its source theorems, so it is
provable from the declarations it is allowed to use.

The generator and validator are public; the generated file is not.

## Licence

The code is MIT-licensed. The Lean library in `fpbench/data/lean` derives from
the Megalodon corpus and stays under that corpus's terms.
