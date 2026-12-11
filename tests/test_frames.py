"""Models on a frame: `model_on` is given a sentence and a tree of worlds, and finds letters and
orders for the worlds with which the sentence holds at the first, or that there are none.

`test_countermodels` asks for a model of the negation of each non-theorem on each model that
its tableau describes, as a frame with that model's letters and orders given: it is found, and
the negation holds in it. `test_theorems` asks for one of the negation of each theorem on a
few frames, where there is none.
"""

import pytest

from test_models import NON_THEOREMS, THEOREMS

FRAMES = ["{}", "{ sees := [{}] }", "{ sees := [{}, {}] }", "{ sees := [{ sees := [{}] }, {}] }",
          "{ sees := [{ sees := [{ sees := [{}] }] }] }",
          "{ sees := [{ system := 1 }, { system := 2 }] }",
          "{ sees := [{ system := 1, sees := [{ system := 2 }] }, { system := 2, sees := [{ system := 1 }, {}] }] }"]


@pytest.mark.parametrize("A", NON_THEOREMS)
def test_countermodels(decider, A):
    """A non-theorem's negation has a model on the frame of each countermodel."""
    for model in decider.models_lean(A):
        found = decider.model_on(f"¬({A})", model)
        assert found is not None and decider.satisfied(f"¬({A})", found) and not decider.satisfied(A, found)


@pytest.mark.parametrize("A", THEOREMS)
def test_theorems(decider, A):
    """A theorem's negation has no model, on any frame: here, on a few."""
    for frame in FRAMES:
        assert decider.model_on(f"¬({A})", frame) is None


def has(decider, A, frame):
    """Whether `frame` has a model of `A`: one that is found is checked, that `A` holds in it."""
    found = decider.model_on(A, frame)
    assert found is None or decider.satisfied(A, found)
    return found is not None


def test_by_hand(decider, lean):
    assert has(decider, "¬(□p → p)", "{}")
    assert has(decider, "p ∧ ¬q", "{}")
    # an order is given where the sentence asks for one, and a circle can't be
    assert has(decider, "□p ≺ □q ∧ □q ≺ □r", "{}")
    assert has(decider, "□p ≼ □q ∧ □q ≼ □p ∧ □q ≺ □r", "{}")
    assert not has(decider, "□p ≺ □q ∧ □q ≺ □p", "{ sees := [{}] }")
    assert not has(decider, "□p ≺ □q ∧ □q ≼ □r ∧ □r ≼ □p", "{}")
    # one order at one world and the other at another: so the frame has to have two
    assert not has(decider, "◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ sees := [{}] }")
    assert has(decider, "◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ sees := [{}, {}] }")
    # what is found is a term that Lean reads
    lean("import RTableau\nexample : Tableau.Model := " + decider.model_on("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ sees := [{}, {}] }"))
    # the frame is all that is given: Löb's axiom fails on none, and ¬□⊥ wants a world below
    assert not has(decider, "¬(□(□p → p) → □p)", "{ sees := [{ sees := [{}] }, {}] }")
    assert not has(decider, "¬□⊥ ∧ □□⊥", "{}")
    assert has(decider, "¬□⊥ ∧ □□⊥", "{ sees := [{}] }")


def test_given(decider):
    """What the frame has at a world is given of the model: each of its letters is a sentence
    that is to hold there, `¬p` as well as `p`, and its order is that of the boxed formulas in
    it. A world with nothing written is left to the search."""
    assert has(decider, "p ∨ q", "{}")
    assert has(decider, "p ∨ q", '{ letters := ["¬p"] }')
    assert not decider.satisfied("p", decider.model_on("p ∨ q", '{ letters := ["¬p"] }'))
    assert not has(decider, "p ∨ q", '{ letters := ["¬p", "¬q"] }')
    assert not has(decider, "¬p", '{ letters := ["p"] }')
    # a letter that the sentence doesn't have, and a sentence that is not a letter
    assert has(decider, "p", '{ letters := ["r", "¬(p ∧ q)"] }')
    assert decider.satisfied("r ∧ ¬q", decider.model_on("p", '{ letters := ["r", "¬(p ∧ q)"] }'))
    assert has(decider, "◇p", '{ sees := [{ letters := ["¬p"] }, {}] }')
    assert not has(decider, "◇p", '{ letters := ["□¬p"], sees := [{}, {}] }')
    # an order, of the boxed formulas that are in it: those in none are where the sentence has them
    assert not has(decider, "□p ≼ □q", '{ order := [["□q"], ["□p"]] }')
    assert has(decider, "□p ≼ □q", '{ order := [["□q", "□p"]] }')
    assert has(decider, "□r ≺ □p ∧ □p ≼ □q", '{ order := [["□p"], ["□q"]] }')
    # it is the order of what first holds at the world, as a model's is: □p held above
    assert has(decider, "□p ∧ □(□p ≺ □q)", '{ letters := ["¬□q"], sees := [{ order := [["□q"], ["□p"]] }] }')


def test_programs(decider):
    """Two programs that each cooperate on the first of three proofs to be found, with what is
    assumed of how one of the proofs is come by. Given the letters of each world, the model in
    which neither acts where two more levels of consistency hold is found at once, on a frame
    where it takes most of a minute with nothing given; and with the two proofs of cooperation
    found together, as is assumed besides, those letters have no model."""
    def program(x, y):
        a, b, e = f"□□C{y}", f"□(□D{y} ≺ □D{x})", f"□(D{x} → C{y})"
        return (f"(C{x} ↔ {a} ≼ {b} ∧ {a} ≼ {e}) ∧ (D{x} ↔ {b} ≺ {a} ∨ {e} ≺ {a})"
                f" ∧ ({e} → □C{y} ≼ {e} ∨ □¬D{x} ≼ {e})")
    programs = f"({program('₁', '₂')}) ∧ ({program('₂', '₁')})"
    neither = "¬□□⊥ ∧ ¬(C₁ ∧ C₂)"
    def world(holding, sees=""):
        letters = ", ".join(f'"{a}"' if a in holding else f'"¬{a}"' for a in ["C₁", "D₁", "C₂", "D₂"])
        return f"{{ letters := [{letters}]{', sees := [' + sees + ']' if sees else ''} }}"
    frame = world([], ", ".join([world(["C₁", "D₂"], world(["C₁", "D₂"])), world(["D₁", "C₂"], world(["D₁", "C₂"])), world(["D₁", "D₂"])]))
    found = decider.model_on(f"⊡({programs}) ∧ {neither}", frame)
    assert found is not None and decider.satisfied(f"⊡({programs}) ∧ {neither}", found)
    assert decider.satisfied("¬C₁ ∧ ¬D₁ ∧ ¬C₂ ∧ ¬D₂ ∧ ◇(C₁ ∧ D₂ ∧ ¬□⊥) ∧ ◇(D₁ ∧ C₂ ∧ ¬□⊥) ∧ ◇(D₁ ∧ D₂)", found)
    same = "□□C₂ ≼ □□C₁ ∧ □□C₁ ≼ □□C₂"
    assert decider.model_on(f"⊡({programs} ∧ {same}) ∧ {neither}", frame) is None


def test_fixed_point(decider):
    """The letters of a fixed point are found: a Rosser sentence holds or doesn't at the last
    world as the order there has it, and can't hold above one where it doesn't."""
    rosser = "⊡(R ↔ □¬R ≼ □R)"
    assert has(decider, f"{rosser} ∧ R", "{}")
    assert has(decider, f"{rosser} ∧ ¬R", "{}")
    assert not has(decider, f"{rosser} ∧ ¬□⊥ ∧ R", "{ sees := [{}] }")


@pytest.mark.parametrize("frame", ['{ letters := ["(p"] }', '{ order := [["p"]] }', '{ sees := [{ order := [["□p ≺ □q"]] }] }',
                                   '{ letters := "p" }', '{ sees := [p] }', "{", "m"])
def test_frame_error(decider, frame):
    """A frame has to be a term that Lean reads as a model, of sentences and orders of boxed
    formulas."""
    with pytest.raises(ValueError):
        decider.model_on("p", frame)


def test_sentence_error(decider):
    with pytest.raises(ValueError):
        decider.model_on("□(p", "{}")
