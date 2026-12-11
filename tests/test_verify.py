"""Lean's check of the decider's tableaux, by the verifier.

The verifier accepts a tableau only if each of its rules was applied as it should be: a closed
tableau is then a derivation of its sentence, in GL with what the rules for comparisons rest on
assumed, theorems of R⁻, and an open one has a branch whose model is a countermodel. So what a
verified tableau shows of its sentence is proved, whatever the lists say of it, and the lists
and the sentences at random are here for the verifier's sake: it must accept every tableau the
decider builds.
"""

import pytest

import test_gl
import test_witness
from rtableau import LeanError

SENTENCES = test_gl.THEOREMS + test_gl.NON_THEOREMS + test_witness.SENTENCES


@pytest.mark.parametrize("sentence", SENTENCES)
def test_verified(decider, verifier, sentence):
    tableau = decider.lean(sentence)
    proof = verifier.verify(tableau)
    assert proof.startswith("import RVerify\n")
    assert proof.endswith("theorem proof : t.verdict := t.verified\n")
    assert tableau.removeprefix("import RTableau\n") in proof


@pytest.mark.parametrize("sentence", test_witness.sentences(seed=1987, count=200, depth=4))
def test_random(decider, verifier, sentence):
    verifier.verify(decider.lean(sentence))


def test_a_closed_tableau_left_open(decider, verifier):
    """A tableau that stops before it should claims a countermodel that isn't one."""
    for sentence, clash in [("□(□p → p) → □p", '(.closed 1 "p")'), ("□p ≺ □q → □p", '(.closed 0 (.box "p"))')]:
        tableau = decider.lean(sentence)
        assert clash in tableau
        with pytest.raises(LeanError):
            verifier.verify(tableau.replace(clash, ".exhausted"))


def test_an_open_tableau_closed(decider, verifier):
    """A tableau that closes without a clash claims a derivation that isn't one, and so does one
    that closes on comparisons that don't go round in a circle from a strict one."""
    tableau = decider.lean("□p → p")
    assert ".exhausted" in tableau
    with pytest.raises(LeanError):
        verifier.verify(tableau.replace(".exhausted", '(.closed 0 "p")'))
    tableau = decider.lean("□p ≼ □q → □p ≺ □q")
    assert ".exhausted" in tableau
    with pytest.raises(LeanError):
        verifier.verify(tableau.replace(".exhausted", '(.cycle 0 [(.preceq "p" "q"), (.preceq "q" "p")])'))


def test_a_rule_for_comparisons_misapplied(decider, verifier):
    """`□p ≺ □q` gives `□p`, and not `□q`: the tableau that has it give `□q` would prove
    `□p ≺ □q → □q`, which is not a theorem."""
    tableau = decider.lean("□p ≺ □q → □p")
    assert '(.box "p")' in tableau
    verifier.verify(tableau)
    with pytest.raises(LeanError):
        verifier.verify(tableau.replace('(.box "p")', '(.box "q")'))


def test_a_sentence_of_GL_is_decided_in_GL(decider, verifier):
    """The tableau of a sentence with no comparison can't close on comparisons."""
    tableau = decider.lean("□p → p")
    with pytest.raises(LeanError):
        verifier.verify(tableau.replace(".exhausted", '(.cycle 0 [(.prec "p" "p")])'))
