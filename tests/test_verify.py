"""The verifier's check of the decider's tableaux for sentences of GL: Lean proves, with
`ProvabilityLogic`, that a sentence whose tableau closes is in `LogicGL` and that one whose
tableau doesn't is not. Lean is run for each, which takes a couple of seconds, so it is a few
of the sentences of `test_gl.py`, with each rule of the tableau among them."""

import pytest

from rtableau import LeanError

THEOREMS = [
    "□(□p → p) ↔ □p",
    "□(□p → q) → □(□p → □q)",
    "◇p → ◇(p ∧ □¬p)",
    "⊡(p ↔ ¬□p) → (p ↔ ¬□⊥)",
    "◇(p ∨ q) ↔ (◇p ∨ ◇q)",
    "¬◇p ↔ □¬p",
    "((p ↔ q) ↔ r) ↔ (p ↔ (q ↔ r))",
]

NON_THEOREMS = [
    "□p → p",
    "□◇p → ◇□p",
    "□(⊡p → q) ∨ □(⊡q → p)",
    "(□p → □q) → □(p → q)",
    "□(p ↔ ¬□p) → (p ↔ ¬□⊥)",
    "(p ↔ q) → (p ∧ q)",
]


@pytest.mark.parametrize("sentence", THEOREMS)
def test_theorem(decider, verifier, sentence):
    assert decider.closed(sentence)
    assert "theorem proof" in verifier.verify(decider.lean(sentence))


@pytest.mark.parametrize("sentence", NON_THEOREMS)
def test_non_theorem(decider, verifier, sentence):
    assert not decider.closed(sentence)
    verifier.verify(decider.lean(sentence))


def test_wrong_sentence(decider, verifier):
    """A tableau is not a proof of a sentence that is not its own, closed or open."""
    closed, open_ = decider.lean("□p → □□p"), decider.lean("□p → p")
    sentence = lambda file: next(line for line in file.splitlines() if "sentence :=" in line)
    for file, other in (closed, open_), (open_, closed):
        with pytest.raises(LeanError):
            verifier.verify(file.replace(sentence(file), sentence(other)))


def test_wrong_leaf(decider, verifier):
    """A branch that is said to close on what it doesn't have is no derivation."""
    with pytest.raises(LeanError):
        verifier.verify(decider.lean("□p → p").replace(".exhausted", '(.closed 0 "p")'))


@pytest.mark.parametrize("sentence", ["□p ≺ □q → □p", "□₁(□₁p → p) → □₁p", "□₁p → □₂p"])
def test_not_gl(decider, verifier, sentence):
    """Nothing is verified of a sentence with a comparison, or a box of a numbered system."""
    with pytest.raises(LeanError):
        verifier.verify(decider.lean(sentence))
