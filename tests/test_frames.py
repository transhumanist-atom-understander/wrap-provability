"""Models on a frame: `model_on` is given a sentence and a tree of worlds, and finds letters and
orders for the worlds with which the sentence holds at the first, or that there are none.

`test_countermodels` asks for a model of the negation of each non-theorem on each model that
its tableau describes, as a frame with that model's letters and orders given: it is found, and
the negation holds in it. `test_theorems` asks for one of the negation of each theorem on frames at random, where
there is none. `test_random` does both for sentences at random, on the frames of models at
random, and there `witness_semantics` says what a model must do, so that a sentence has a model
on a frame if it holds in one of the models tried on it.
"""

import pytest
from hypothesis import given, settings, strategies as st

import test_gl
import test_witness
from test_models import NON_THEOREMS, THEOREMS, models
from witness_semantics import satisfied, sentence, spelled, term


def frame(model):
    """The frame of a model as `witness_semantics` has one: its worlds, and nothing at them."""
    return {"letters": [], "order": [], "sees": [frame(w) for w in model["sees"]]}


@pytest.mark.parametrize("A", NON_THEOREMS)
def test_countermodels(decider, A):
    """A non-theorem's negation has a model on the frame of each countermodel."""
    for model in decider.models_lean(A):
        found = decider.model_on(f"¬({A})", model)
        assert found is not None and decider.satisfied(f"¬({A})", found) and not decider.satisfied(A, found)


@pytest.mark.parametrize("A", THEOREMS)
def test_theorems(decider, A):
    """A theorem's negation has no model, on any frame: here, on some at random."""
    @settings(max_examples=5)
    @given(models(sentence(decider.lean(A))))
    def none(model):
        assert decider.model_on(f"¬({A})", term(frame(model))) is None

    none()


@settings(max_examples=300)
@given(test_witness.sentences, st.data())
def test_random(decider, A, data):
    """On sentences and frames at random: the model that is found is one, and where a model
    at random is one, on its frame one is found."""
    model = data.draw(models(A))
    found = decider.model_on(spelled(A), term(frame(model)))
    assert found is None or decider.satisfied(spelled(A), found)
    assert found is not None or not satisfied(A, model)


def test_by_hand(decider, lean):
    assert decider.model_on("¬(□p → p)", "{}") == "{}"
    assert decider.model_on("p ∧ ¬q", "{}") == '{ letters := ["p"] }'
    # an order is given where the sentence asks for one, and a circle can't be
    assert decider.model_on("□p ≺ □q ∧ □q ≺ □r", "{}") == '{ order := [["□p"], ["□q"], ["□r"]] }'
    assert decider.model_on("□p ≼ □q ∧ □q ≼ □p ∧ □q ≺ □r", "{}") == '{ order := [["□p", "□q"], ["□r"]] }'
    assert decider.model_on("□p ≺ □q ∧ □q ≺ □p", "{ sees := [{}] }") is None
    assert decider.model_on("□p ≺ □q ∧ □q ≼ □r ∧ □r ≼ □p", "{}") is None
    # one order at one world and the other at another: so the frame has to have two
    assert decider.model_on("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ sees := [{}] }") is None
    found = decider.model_on("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ sees := [{}, {}] }")
    assert lean(f"import RTableau\n#eval IO.print ({found} : Tableau.Model).lean").strip() == found
    assert found == '{ sees := [\n  { order := [["□p"], ["□q"]] },\n  { order := [["□q"], ["□p"]] } ] }'
    # the frame is all that is given: Löb's axiom fails on none, and ¬□⊥ wants a world below
    assert decider.model_on("¬(□(□p → p) → □p)", "{ sees := [{ sees := [{}] }, {}] }") is None
    assert decider.model_on("¬□⊥ ∧ □□⊥", "{}") is None
    assert decider.model_on("¬□⊥ ∧ □□⊥", "{ sees := [{}] }") == "{ sees := [\n  {} ] }"


def test_given(decider):
    """What the frame has at a world is given of the model: each of its letters is a sentence
    that is to hold there, `¬p` as well as `p`, and its order is that of the boxed formulas in
    it. A world with nothing written is left to the search."""
    assert decider.model_on("p ∨ q", "{}") == '{ letters := ["p"] }'
    assert decider.model_on("p ∨ q", '{ letters := ["¬p"] }') == '{ letters := ["q"] }'
    assert decider.model_on("p ∨ q", '{ letters := ["¬p", "¬q"] }') is None
    assert decider.model_on("¬p", '{ letters := ["p"] }') is None
    # a letter that the sentence doesn't have, and a sentence that is not a letter
    assert decider.model_on("p", '{ letters := ["r", "¬(p ∧ q)"] }') == '{ letters := ["p", "r"] }'
    assert decider.model_on("◇p", '{ sees := [{ letters := ["¬p"] }, {}] }') == '{ sees := [\n  {},\n  { letters := ["p"] } ] }'
    assert decider.model_on("◇p", '{ letters := ["□¬p"], sees := [{}, {}] }') is None
    # an order, of the boxed formulas that are in it: those in none are where the sentence has them
    assert decider.model_on("□p ≼ □q", '{ order := [["□q"], ["□p"]] }') is None
    assert decider.model_on("□p ≼ □q", '{ order := [["□q", "□p"]] }') == '{ order := [["□p", "□q"]] }'
    assert decider.model_on("□r ≺ □p ∧ □p ≼ □q", '{ order := [["□p"], ["□q"]] }') == '{ order := [["□r"], ["□p"], ["□q"]] }'
    # it is the order of what first holds at the world, as a model's is: □p held above
    assert decider.model_on("□p ∧ □(□p ≺ □q)", '{ letters := ["¬□q"], sees := [{ order := [["□q"], ["□p"]] }] }') is not None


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
    assert decider.model_on(f"{rosser} ∧ R", "{}") == '{ letters := ["R"], order := [["□¬R"], ["□R"]] }'
    assert decider.model_on(f"{rosser} ∧ ¬R", "{}") == '{ order := [["□R"], ["□¬R"]] }'
    assert decider.model_on(f"{rosser} ∧ ¬□⊥ ∧ R", "{ sees := [{}] }") is None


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
