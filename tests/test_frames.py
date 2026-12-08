"""Models on a frame: `model_on` is given a sentence and a tree of worlds, and finds letters and
orders for the worlds with which the sentence holds at the first, or that there are none.

`test_countermodels` asks for a model of the negation of each non-theorem on the frame of each
model that its tableau describes, where there is one: it is found, and the negation holds in
it. `test_theorems` asks for one of the negation of each theorem on frames at random, where
there is none. `test_random` does both for sentences at random, on the frames of models at
random, and there `witness_semantics` says what a model must do, so that a sentence has a model
on a frame if it holds in one of the models tried on it.
"""

import pytest

import test_gl
import test_witness
from test_models import NON_THEOREMS, THEOREMS, models
from witness_semantics import satisfied, sentence, term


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
    for model in models(seed=A, count=5, A=sentence(decider.lean(A))):
        assert decider.model_on(f"¬({A})", term(frame(model))) is None


@pytest.mark.parametrize("A", test_witness.sentences(seed=2024, count=150, depth=3))
def test_random(decider, A):
    """On sentences and frames at random: the model that is found is one, and where a model
    at random is one, on its frame one is found."""
    B = sentence(decider.lean(A))
    for model in models(seed=A, count=4, A=B):
        found = decider.model_on(A, term(frame(model)))
        assert found is None or decider.satisfied(A, found)
        assert found is not None or not satisfied(B, model)


def test_by_hand(decider):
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
    assert decider._eval(f"Tableau.model ({found})") == found
    assert found == '{ sees := [\n  { order := [["□p"], ["□q"]] },\n  { order := [["□q"], ["□p"]] } ] }'
    # the frame is all that is given: Löb's axiom fails on none, and ¬□⊥ wants a world below
    assert decider.model_on("¬(□(□p → p) → □p)", "{ sees := [{ sees := [{}] }, {}] }") is None
    assert decider.model_on("¬□⊥ ∧ □□⊥", "{}") is None
    assert decider.model_on("¬□⊥ ∧ □□⊥", "{ sees := [{}] }") == "{ sees := [\n  {} ] }"


def test_frame_only(decider):
    """What the frame has for letters and orders is not looked at."""
    assert decider.model_on("¬p ∧ □q ≺ □p", '{ letters := ["p"], order := [["□p"], ["□q"]] }') == '{ order := [["□q"], ["□p"]] }'


def test_fixed_point(decider):
    """The letters of a fixed point are found: a Rosser sentence holds or doesn't at the last
    world as the order there has it, and can't hold above one where it doesn't."""
    rosser = "⊡(R ↔ □¬R ≼ □R)"
    assert decider.model_on(f"{rosser} ∧ R", "{}") == '{ letters := ["R"], order := [["□¬R"], ["□R"]] }'
    assert decider.model_on(f"{rosser} ∧ ¬R", "{}") == '{ order := [["□R"], ["□¬R"]] }'
    assert decider.model_on(f"{rosser} ∧ ¬□⊥ ∧ R", "{ sees := [{}] }") is None


@pytest.mark.parametrize("frame", ['{ letters := "p" }', '{ sees := [p] }', "{", "m"])
def test_frame_error(decider, frame):
    """A frame has to be a term that Lean reads as a model."""
    with pytest.raises(ValueError):
        decider.model_on("p", frame)


def test_sentence_error(decider):
    with pytest.raises(ValueError):
        decider.model_on("□(p", "{}")
