"""Boxes of several systems: `□₁A` is provability in system 1, `□₂A` in system 2, and `□A` in
the system with no number. Each is a box of GL, and what one system proves it is proved to
prove by every other, `□₁A → □₂□₁A`: the logic CS of Carlson and Smoryński. A comparison is of
two boxed formulas, of whatever systems.

There are two lists, theorems and non-theorems, as for one system, and `test_models` and
`test_frames` have them too: the models that open tableaux describe, and the models found on
their frames. The rest is how systems are written, the models, and Critch's theorem.
"""

import pytest

THEOREMS = [
    # each box is a box of GL
    "□₁(p → q) → (□₁p → □₁q)",
    "□₁p → □₁□₁p",
    "□₁(□₁p → p) → □₁p",
    "□₂(□₂p → p) → □₂p",
    "◇₁p → ◇₁(p ∧ □₁¬p)",
    # what a system proves, every system proves that it proves
    "□₁p → □₂□₁p",
    "□₁p → □□₁p",
    "□p → □₁□p",
    "□₁p → □₂□₃□₁p",
    "□₁p ∧ □₂p → □₁□₂p ∧ □₂□₁p",
    "□₁□₂p → □₁□₁□₂p",
    "◇₂◇₁p → ◇₁p",
    "□₁⊥ → □₂□₁⊥",
    "◇₂□₁⊥ → □₁⊥ ∨ ◇₂(□₁⊥ ∧ □₂¬□₁⊥)",
    # Löb's theorem for what all the systems prove, which is the box of a system too
    "□₁((□₁p ∧ □₂p) → p) ∧ □₂((□₁p ∧ □₂p) → p) → □₁p ∧ □₂p",
    # a comparison of system 1 is of boxes of system 1
    "□p ≺₁ □q ↔ □₁p ≺ □₁q",
    "□₁p ≼₁ □q ↔ □₁p ≼ □₁q",
    # comparisons, of the boxed formulas of one system and of two: they persist for every system
    "□₁p ≺ □₁q → □₂(□₁p ≺ □₁q)",
    "□₁p ≺ □₂q → □₁(□₁p ≺ □₂q) ∧ □₂(□₁p ≺ □₂q) ∧ □₃(□₁p ≺ □₂q)",
    "□₁p ∧ ¬□₂q → □₁p ≺ □₂q",
    "□₁p ∧ ¬□₂q → □₃(□₁p ≺ □₂q)",
    "□₁p ≺ □₂q → □₁p",
    "□₁p ≺ □₂q ∧ □₂q ≺ □₃r → □₁p ≺ □₃r",
    "□₁p ∨ □₂q → □₁p ≼ □₂q ∨ □₂q ≺ □₁p",
    "¬(□₁p ≺ □₂q ∧ □₂q ≼ □₁p)",
    "◇₂(□₁p ≺ □₁q) ∧ □₁q → □₁p",
    "□₁p ≺ □₂q → □₃(□₂q → □₁p)",
    # Rosser's theorem for system 1, as system 2 sees it
    "⊡₁(R ↔ □₁¬R ≺ □₁R) → (□₁R → □₁⊥)",
    "⊡₁(R ↔ □₁¬R ≺ □₁R) ∧ □₂(R ↔ □₁¬R ≺ □₁R) → □₂(□₁R → □₁⊥)",
    # a sentence that says system 2 refutes it before system 1 proves it: if 1 proves it, 2 is
    # inconsistent or 1 is, and 1 knows as much
    "⊡₁(R ↔ □₂¬R ≺ □₁R) ∧ □₂(R ↔ □₂¬R ≺ □₁R) → (□₁R → □₁⊥ ∨ □₂⊥)",
]

NON_THEOREMS = [
    # nothing is assumed of how the systems stand to each other
    "□₁p → □₂p",
    "□₁p → □p",
    "□p → □₁p",
    "□₁⊥ → □₂⊥",
    "□₂⊥ → □₁⊥",
    "□₁□₂p → □₂p",
    # what a system proves another need not prove that a third proves, or that it does itself
    "□₁p → □₁□₂p",
    "□₁p → □₂□₂p",
    "□₁□₂p → □₂□₁p",
    "◇₁◇₂p → ◇₁p",
    # Löb's theorem is of one system
    "□₁(□₂p → p) → □₁p",
    "□₁(□₂p → p) → □₂p",
    "□₂(□₁p → p) → □₂p",
    # consistency of one says nothing of the other
    "◇₁⊤ → ◇₂⊤",
    "◇₁⊤ → ◇₁◇₂⊤",
    "◇₁⊤ ∧ ◇₂⊤ → ◇₁◇₂⊤",
    "□₁◇₂⊤ → □₁⊥",
    # nor does one system's proof come before the other's
    "□₁p ≺ □₂p",
    "□₁p ∧ □₂p → □₁p ≼ □₂p",
    "□₁p ≼ □₂p → □₂p",
    "□₁p ≺ □₁q → □₂p ≺ □₂q",
    "□₁p ≼ □₂q ∧ □₂q ≼ □₁p → (□₁r → □₂r)",
    "⊡₁(R ↔ □₁¬R ≺ □₁R) → (□₂R → □₂⊥)",
    "⊡₁(R ↔ □₂¬R ≺ □₁R) ∧ □₂(R ↔ □₂¬R ≺ □₁R) → (□₁R → □₁⊥)",
]

# Critch's theorem (Modal Fixpoint Cooperation without Löb's Theorem): three agents, each of
# whom cooperates if its own system proves that everyone cooperates if every system proves
# that everyone does. Then everyone cooperates.
EVERYONE = "(A ∧ B ∧ C)"
TRUSTED = f"(□₁{EVERYONE} ∧ □₂{EVERYONE} ∧ □₃{EVERYONE} → {EVERYONE})"
AGENTS = [f"□₁{TRUSTED} → A", f"□₂{TRUSTED} → B", f"□₃{TRUSTED} → C"]



@pytest.mark.parametrize("sentence", THEOREMS)
def test_theorems(decider, sentence):
    assert decider.closed(sentence)


@pytest.mark.parametrize("sentence", NON_THEOREMS)
def test_non_theorems(decider, sentence):
    assert not decider.closed(sentence)


def test_by_hand(decider):
    """A world is of a system: the worlds above see it for that one. Here the first world sees
    a world for system 1, where p holds, and below that one for system 2, where it doesn't."""
    model = '{ sees := [{ system := 1, letters := ["p"], sees := [{ system := 2 }] }] }'
    assert decider.satisfied("□₁p ∧ ¬□₂p ∧ ¬□₁□₂p ∧ □□₂p ∧ ◇₂⊤ ∧ □₂□₁⊥", model)
    # □₁⊥ first holds at the second world, which sees none for system 1, and □₂⊥ at the third
    assert decider.satisfied("□₁(□₁⊥ ≺ □₂⊥ ∧ ¬□₂⊥) ∧ □₂(□₁⊥ ≺ □₂⊥ ∧ □₂⊥)", '{ sees := [{ system := 1, sees := [{ system := 2 }] }] }')
    # an order is of the boxed formulas of any system that first hold at its world
    assert decider.satisfied("□₂⊥ ≺ □₁⊥ ∧ □₁⊥ ≺ □⊥", '{ order := [["□₂⊥"], ["□₁⊥"]] }')


def test_model_on(decider):
    """The system of each world is the frame's."""
    found = decider.model_on("□₁p ∧ ¬□₂p ∧ ◇₁⊤", "{ sees := [{ system := 2 }, { system := 1 }] }")
    assert found is not None and decider.satisfied("□₁p ∧ ¬□₂p ∧ ◇₁⊤ ∧ ◇₂¬p", found)
    assert decider.model_on("□₁p ∧ ¬□₂p", "{ sees := [{ system := 1 }] }") is None
    assert decider.model_on("□₁p ≺ □₂q ∧ □₂q", '{ order := [["□₂q"], ["□₁p"]] }') is None


def test_parse(decider):
    """A system is written straight after its box, diamond or boxdot; `□₀` is `□`; a comparison
    written with a system is of boxes of that system, written with it or with none; and a
    letter may have subscript digits in it, after its first character."""
    same = lambda A, B: decider.sentence_tex(A) == decider.sentence_tex(B)
    assert same("⊡₁₂r", "r ∧ □₁₂r") and not same("□₁₂r", "□₁r")
    assert same("□₀p", "□p") and not same("□₁p", "□p")
    assert same("□p ≺₁ □₁q", "□₁p ≺ □₁q") and same("□p ≼₂ □q", "□₂p ≼ □₂q")
    assert decider.closed("□C₁ → □C₁ ∧ ¬□₂⊥ ∨ □₂C₁")
    assert not decider.closed("□C₁ → □₁C₁")


@pytest.mark.parametrize("sentence", ["□₂p ≺₁ □q", "□p ≼₁ □₂q", "p ≺₁ □q"])
def test_parse_error(decider, sentence):
    with pytest.raises(ValueError):
        decider.closed(sentence)


def test_models(decider):
    """A model of an open branch has each world of the system it was started for, and is drawn
    with it."""
    [model] = decider.models_lean("□₁p → □₁□₂p")
    assert "system := 1" in model and "system := 2" in model
    assert decider.satisfied("□₁p ∧ ◇₁◇₂¬p", model)
    assert list(decider.models_tex("□₁p → □₁□₂p")) == [decider.model_tex(model)]
    assert decider.model_tex("{ sees := [{ system := 1 }] }") != decider.model_tex("{ sees := [{ system := 2 }] }")
    decider.tex("□₁p → □₁□₂p")


@pytest.mark.parametrize("sentence", ["□₁p → □₁□₂p", "□₁p ≺ □₂q → □₃(□₂q → □₁p)", "□₁p ≼ □₂p → □₂p"])
def test_lean(decider, lean, sentence):
    """The Lean file of a tableau with systems is one that Lean reads, and so is the Lean term
    of each of its models."""
    lean(decider.lean(sentence))
    for model in decider.models_lean(sentence):
        lean(f"import RTableau\nexample : Tableau.Model := {model}")


def test_critch(decider):
    """Everyone cooperates, if what the agents are is true and provable in each system, and
    that is what `follows` takes of premises. With one system left not knowing it, they need
    not: the third agent's system may prove anything."""
    everyone = EVERYONE[1:-1]
    assert decider.follows(AGENTS, everyone)
    assert decider.proved(AGENTS, everyone, [(AGENTS, everyone)])
    what = " ∧ ".join(f"({agent})" for agent in AGENTS)
    assert not decider.closed(f"({what}) → {everyone}")
    assert not decider.closed(f"({what}) ∧ □₁({what}) ∧ □₂({what}) → {everyone}")
    # and no two of them cooperate for the third's defecting
    assert not decider.follows(AGENTS[:2], "A ∧ B")


def test_argument(decider):
    """The sentence that `follows` decides is there to ask other things of: here, the model
    in which two of Critch's agents don't cooperate, with nothing known of the third."""
    argument = decider.argument(AGENTS[:2], "A ∧ B")
    assert not decider.closed(argument)
    assert all(not decider.satisfied(argument, model) for model in decider.models_lean(argument))
    assert decider.argument([], "p") == "p"
    assert decider.closed(f"({decider.argument(['p'], 'q')}) ↔ (⊡p → q)")
    assert decider.closed(f"({decider.argument(['p', '□₁q'], '□₂r')}) ↔ ((p ∧ □₁q) ∧ □₁(p ∧ □₁q) ∧ □₂(p ∧ □₁q) → □₂r)")
    with pytest.raises(ValueError):
        decider.argument(["□(p"], "q")


def test_follows(decider):
    """Premises are provable in each system that the premises or the conclusion speak of, and
    in the one system if there is one."""
    assert decider.follows(["p"], "□₁p ∧ □₂□₁p")
    assert decider.follows(["p"], "□₁p ∧ □₂p")
    assert decider.follows(["p → □₂q"], "□₁□₁(p → □₂q)")
    assert not decider.follows(["□₁p"], "□₂p")
    assert not decider.follows(["p"], "□₁p ∧ ◇₂⊤")
