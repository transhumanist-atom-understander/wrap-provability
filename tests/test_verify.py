"""Lean's check of the decider's tableaux, by the verifier.

The verifier accepts a tableau only if each of its rules was applied as it should be: a closed
tableau is then a derivation of its sentence, in GL with what the rules for comparisons rest on
assumed, theorems of R⁻, and an open one has a branch whose model is a countermodel. So what a
verified tableau shows of its sentence is proved, whatever the lists say of it, and the lists
and the sentences at random are here for the verifier's sake: it must accept every tableau the
decider builds, and say of it what the decider does.
"""

import json

import pytest

import test_gl
import test_witness
from rtableau import LeanError

SENTENCES = test_gl.THEOREMS + test_gl.NON_THEOREMS + test_witness.SENTENCES


def shown(proof):
    """What the Lean file `proof`, as `verify` gives it, says is proved: whether the sentence
    is a theorem, and of which logic."""
    claim = proof.split("\n")[2]
    for logic in ["GL", "R⁻"]:
        for theorem in [True, False]:
            if claim.endswith(f" is {'' if theorem else 'not '}a theorem of {logic}"):
                return theorem, logic
    raise AssertionError(claim)


def check(decider, verifier, sentence):
    """The verifier proves of `sentence` what the decider says of it."""
    proof = verifier.verify(sentence)
    assert proof.startswith("import RVerify\n\n-- ")
    assert proof.endswith(" := tableau% " + json.dumps(sentence, ensure_ascii=False)
                          + "\n\ntheorem proof : t.verdict := t.verified\n")
    comparison = "≺" in sentence or "≼" in sentence
    assert shown(proof) == (decider.closed(sentence), "R⁻" if comparison else "GL")


@pytest.mark.parametrize("sentence", SENTENCES)
def test_verified(decider, verifier, sentence):
    check(decider, verifier, sentence)


@pytest.mark.parametrize("sentence", test_witness.sentences(seed=1987, count=200, depth=4))
def test_random(decider, verifier, sentence):
    check(decider, verifier, sentence)


@pytest.mark.parametrize("sentence", ["□(□p → p) → □p", "□p → p", "⊡(Π ↔ □□Π ≺ □Π) → □Π", "□⊤ ≺ □⊥"])
def test_the_lean_file_of_a_tableau(decider, verifier, sentence):
    """The tableau that Lean reads from its file is verified as the one it builds is."""
    tableau = decider.lean(sentence)
    proof = verifier.verify_lean(tableau)
    assert proof.startswith("import RVerify\n")
    assert proof.endswith("theorem proof : t.verdict := t.verified\n")
    assert tableau.removeprefix("import RTableau\n") in proof


def test_a_large_tableau(verifier):
    """A tableau of some thousands of lines, open, and closed ones with many worlds, one below
    another, and many comparisons: more than Lean reads in a minute, from a file."""
    chain = "p"
    for n in range(5):
        chain = f"q{n} ∧ ◇({chain})"
    assert shown(verifier.verify(f"¬◇({chain})")) == (False, "GL")
    assert shown(verifier.verify("□p → " + "□" * 32 + "p")) == (True, "GL")
    assert shown(verifier.verify("⊡(c ↔ □d ≺ □c) ∧ ⊡(d ↔ □□c ≺ □d) → □c")) == (True, "R⁻")


def test_a_long_branch(verifier):
    """A branch of some hundreds of lines, which is deeper than Lean goes unless it is told to:
    the verifier tells it."""
    steps = " ∧ ".join(f"(p{n} → p{n + 1})" for n in range(200))
    assert shown(verifier.verify(f"p0 ∧ {steps} → p200")) == (True, "GL")
    assert shown(verifier.verify(f"p0 ∧ {steps} → p201")) == (False, "GL")


def test_comparisons_that_differ_by_a_swap(verifier):
    """The verifier finds a formula by a number worked out from it, and assumes one theorem for
    each number: two comparisons with their letters swapped are not to have the same."""
    first, second = "□(p ∧ q) ≺ □(r ∧ s)", "□(p ∧ r) ≺ □(q ∧ s)"
    assert shown(verifier.verify(f"{first} ∧ {second} → □({first} ∧ {second})")) == (True, "R⁻")


def test_a_sentence_that_does_not_parse(verifier):
    with pytest.raises(ValueError):
        verifier.verify("¬□p ≺ □q")
    with pytest.raises(ValueError):
        verifier.verify("p →")
    verifier.verify("p → p")


def test_a_closed_tableau_left_open(decider, verifier):
    """A tableau that stops before it should claims a countermodel that isn't one."""
    for sentence, clash in [("□(□p → p) → □p", '(.closed 1 "p")'), ("□p ≺ □q → □p", '(.closed 0 (.box "p"))')]:
        tableau = decider.lean(sentence)
        assert clash in tableau
        with pytest.raises(LeanError):
            verifier.verify_lean(tableau.replace(clash, ".exhausted"))


def test_an_open_tableau_closed(decider, verifier):
    """A tableau that closes without a clash claims a derivation that isn't one, and so does one
    that closes on comparisons that don't go round in a circle from a strict one."""
    tableau = decider.lean("□p → p")
    assert ".exhausted" in tableau
    with pytest.raises(LeanError):
        verifier.verify_lean(tableau.replace(".exhausted", '(.closed 0 "p")'))
    tableau = decider.lean("□p ≼ □q → □p ≺ □q")
    assert ".exhausted" in tableau
    with pytest.raises(LeanError):
        verifier.verify_lean(tableau.replace(".exhausted", '(.cycle 0 [(.preceq "p" "q"), (.preceq "q" "p")])'))


def test_a_rule_for_comparisons_misapplied(decider, verifier):
    """`□p ≺ □q` gives `□p`, and not `□q`: the tableau that has it give `□q` would prove
    `□p ≺ □q → □q`, which is not a theorem."""
    tableau = decider.lean("□p ≺ □q → □p")
    assert '(.box "p")' in tableau
    verifier.verify_lean(tableau)
    with pytest.raises(LeanError):
        verifier.verify_lean(tableau.replace('(.box "p")', '(.box "q")'))


def test_a_sentence_of_GL_is_decided_in_GL(decider, verifier):
    """The tableau of a sentence with no comparison can't close on comparisons."""
    tableau = decider.lean("□p → p")
    with pytest.raises(LeanError):
        verifier.verify_lean(tableau.replace(".exhausted", '(.cycle 0 [(.prec "p" "p")])'))
