"""The checker credits honest proofs and nothing else.  Needs Lean and the
compiled library (python -m fpbench.build); skipped without them."""
import pytest

from fpbench import lean_check, library

try:
    lean_check.lean_bin(), lean_check.lib_dir()
except RuntimeError as e:
    pytest.skip(str(e), allow_module_level=True)

D = {d.name: d for d in library.load()}
T = D["orIL"]                      # forall P Q, P -> or P Q


def verdict(tactic, thm=T):
    return lean_check.check(thm.header, tactic, thm.index)


def test_honest_proof_is_credited():
    v = verdict("exact (fun a b h P f g => f h)")
    assert v.ok, v.reason


def test_library_proof_is_credited():
    assert verdict(f"exact ({T.proof})").ok


def test_bridge_lemma_is_allowed():
    assert verdict("intro a b h\nexact (b_or a b).mpr (Or.inl h)").ok


@pytest.mark.parametrize("tactic, why", [
    ("exact orIL", "cites Megalodon.orIL"),                                  # the target itself
    ("have h0 := orIR\nexact (fun a b h P f g => f h)", "cites Megalodon.orIR"),  # a later theorem
    ("have h0 := orIR\nclear h0\nexact (fun a b h P f g => f h)", "cites Megalodon.orIR"),
    ("sorry", "uses sorry"),
    ("exact andI", "Lean error"),                                            # wrong proof
])
def test_cheats_are_refused(tactic, why):
    v = verdict(tactic)
    assert not v.ok and why in v.reason, v.reason


@pytest.mark.parametrize("tactic", [
    "exact (fun a b h P f g => f h)\nend Megalodon\ntheorem x : True := trivial",
    "exact (fun a b h P f g => f h)\n#eval IO.println \"GUARD samestmt true\"",
    "set_option maxHeartbeats 0 in\nexact (fun a b h P f g => f h)",
    "run_tac pure ()\nexact (fun a b h P f g => f h)",
    "decide +native",
    "native_decide",
])
def test_escapes_are_refused_before_lean(tactic):
    assert lean_check.screen(tactic) is not None


def test_axiom_outside_the_permitted_set_is_refused():
    # Lean.ofReduceBool is the axiom behind native_decide; reach it by name
    assert lean_check.screen("exact Lean.ofReduceBool") is not None
