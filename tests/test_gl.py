"""The decider's verdicts on sentences of GL, those with no witness comparison, whose verdict is
well known or follows from GL's semantics on finite transitive irreflexive frames. For these the
tableau is GL's, and decides the sentence."""

import pytest

THEOREMS = [
    # Löb's axiom and what comes with it
    "□(□p → p) → □p",
    "□(□p → p) ↔ □p",
    "□(□(□p → p) → □p)",
    "□(□(q ∧ ◇r) → (q ∧ ◇r)) → □(q ∧ ◇r)",
    "□p → □□p",
    "□(□p → q) → □(□p → □q)",
    "◇¬p → ◇(□p ∧ ¬p)",
    "◇p → ◇(p ∧ □¬p)",
    # the second incompleteness theorem, both ways round
    "¬□⊥ → ¬□¬□⊥",
    "◇⊤ → ◇□⊥",
    "□◇⊤ → □⊥",
    # fixed points: ¬□⊥ for ¬□p, ⊤ for □p, and their uniqueness
    "⊡(p ↔ ¬□p) → (p ↔ ¬□⊥)",
    "⊡(p ↔ □p) → p",
    "(⊡(p ↔ ¬□p) ∧ ⊡(q ↔ ¬□q)) → (p ↔ q)",
    # K, and the duality of □ and ◇
    "□(p → q) → (□p → □q)",
    "□(p → q) → (◇p → ◇q)",
    "□(p ∧ q) ↔ (□p ∧ □q)",
    "◇(p ∨ q) ↔ (◇p ∨ ◇q)",
    "(□p ∨ □q) → □(p ∨ q)",
    "◇◇p → ◇p",
    "¬◇p ↔ □¬p",
    "◇p ∨ □¬p",
    "□⊥ → □p",
    "□⊤",
    # classical tautologies, for the branching rules
    "((p → q) → p) → p",
    "(p → q) → (¬q → ¬p)",
    "p ∨ ¬p",
    "¬(p ∧ ¬p)",
    "((p ↔ q) ↔ r) ↔ (p ↔ (q ↔ r))",
    "⊥ → p",
    "¬⊤ → p",
    # sentence letters other than a Latin letter
    "□(□φ → φ) → □φ",
    "□(p1 → p2) → (□p1 → □p2)",
]

NON_THEOREMS = [
    # axioms of other modal logics
    "□p → p",
    "p → □p",
    "□p → ◇p",
    "p → □◇p",
    "◇p → □◇p",
    "□◇p → ◇□p",
    "□(⊡p → q) ∨ □(⊡q → p)",
    # the converses of what GL proves
    "□□p → □p",
    "◇p → ◇◇p",
    "(□p → □q) → □(p → q)",
    "□(p ∨ q) → (□p ∨ □q)",
    "□(p ↔ ¬□p) → (p ↔ ¬□⊥)",
    # consistency, and what it doesn't give
    "◇⊤",
    "¬□⊥ → □¬□⊥",
    "◇⊤ → (□p → p)",
    "□(□p → p)",
    "p ↔ ¬□p",
    "□p ∨ □¬p",
    # classical non-tautologies
    "(p → q) → (q → p)",
    "(p ↔ q) → (p ∧ q)",
    "p",
]


@pytest.mark.parametrize("sentence", THEOREMS)
def test_theorem(decider, sentence):
    assert decider.closed(sentence)


@pytest.mark.parametrize("sentence", NON_THEOREMS)
def test_non_theorem(decider, sentence):
    assert not decider.closed(sentence)


@pytest.mark.parametrize("method", ["closed", "tex", "sentence_tex", "models_tex", "models_lean", "lean"])
def test_parse_error(decider, method):
    with pytest.raises(ValueError):
        getattr(decider, method)("□(p")


@pytest.mark.parametrize("sentence", [
    "□(□φ → φ) → □φ", "□φ → φ", r"□p_{1} → φ1 ∨ \varphi ∨ {0}", "φx → xφ", "ℕx ∧ Πφ", "¬α_{2}", "□⊥ → ⊥",
    "a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ φ", "□(□φ ≺ □ψ)", "□p ≼ □q ∧ □q ≼ □p → ¬(□p ≺ □r)"])
def test_tex(decider, sentence):
    """LaTeX is given for a sentence, its tableau and its models, whatever its letters are, and
    there are models to draw just when the tableau doesn't close."""
    decider.sentence_tex(sentence)
    decider.tex(sentence)
    assert bool(list(decider.models_tex(sentence))) == (not decider.closed(sentence))
