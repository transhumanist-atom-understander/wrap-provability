"""Models: the ones a tableau's open branches describe, and what holds in a model.

A model is a Lean term, and every one is a model of R⁻, so what the decider says holds in one
is what its verdicts on non-theorems come down to, and what a model written by hand is taken to
show. `test_countermodels` has it check each model that an open tableau describes: the
sentence fails there. A theorem has none, by `test_sound`.
"""

import pytest

import test_gl
import test_systems
import test_witness

THEOREMS = test_gl.THEOREMS + test_witness.THEOREMS + test_systems.THEOREMS
NON_THEOREMS = test_gl.NON_THEOREMS + test_witness.NON_THEOREMS + test_systems.NON_THEOREMS


@pytest.mark.parametrize("A", NON_THEOREMS)
def test_countermodels(decider, A):
    """An open branch describes a countermodel, and the LaTeX of the models is that of each."""
    found = list(decider.models_lean(A))
    assert found and not any(decider.satisfied(A, model) for model in found)
    assert list(decider.models_tex(A)) == [decider.model_tex(model) for model in found]


@pytest.mark.parametrize("A", THEOREMS)
def test_sound(decider, A):
    """A theorem has no model to show."""
    assert list(decider.models_lean(A)) == []


def test_by_hand(decider):
    """A model written by hand shows a non-theorem with no tableau: here, that two boxed
    formulas can be witnessed in one order at one world and the other at another."""
    model = '{ sees := [{ order := [["□p"], ["□q"]] }, { order := [["□q"], ["□p"]] }] }'
    assert decider.satisfied("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", model)
    assert not decider.satisfied("¬(◇(□p ≺ □q) ∧ ◇(□q ≺ □p))", model)
    # neither holds at the first world, where neither boxed formula does
    assert not decider.satisfied("□p ≺ □q ∨ □q ≺ □p ∨ □p ∨ □q", model)
    # with no order, the two are witnessed together, at the last world, where every boxed formula holds
    assert decider.satisfied("□p ≼ □q ∧ □q ≼ □p ∧ ¬(□p ≺ □q)", "{}")
    # a letter holds where the model says, and a world sees the worlds below those it sees
    model = '{ letters := ["p"], sees := [{ letters := ["p"], sees := [{}] }] }'
    assert decider.satisfied("p ∧ ◇p ∧ ◇¬p ∧ ¬□p ∧ ◇□p ∧ ◇□⊥", model)
    # true before false: □q first holds at the second world, □p not until the third
    assert decider.satisfied("◇(□q ≺ □p ∧ ¬□p) ∧ □(□p → □q ≺ □p)", '{ sees := [{ letters := ["q"], sees := [{ letters := ["q"] }] }] }')


def test_order(decider):
    """An order is of the boxed formulas that first hold at its world: those of a list
    together, before those of the next, and the others after them, together; what held already
    at the world above was witnessed before them all, whatever the order says."""
    world = lambda order: f'{{ letters := ["p"], sees := [{{ letters := ["p"], order := {order} }}] }}'
    assert decider.satisfied("□(□q ≺ □r ∧ □r ≼ □s ∧ □s ≼ □r ∧ □s ≺ □t ∧ □t ≼ □u ∧ □u ≼ □t)", world('[["□q"], ["□r", "□s"]]'))
    assert decider.satisfied("□p ∧ □(□p ≺ □q ∧ ¬(□q ≼ □p))", world('[["□q"], ["□p"]]'))
    # a formula is the one written, not one equivalent to it
    assert decider.satisfied("□(□q ≺ □(q ∧ q) ∧ □(q ∧ q) ≼ □¬¬q ∧ □¬¬q ≼ □(q ∧ q))", world('[["□q"]]'))


@pytest.mark.parametrize("model", ['{ letters := ["¬p"] }', '{ letters := ["p q"] }', '{ order := [["p"]] }', '{ order := [["□(p"]] }',
                                   '{ sees := [{ order := [["□p ≺ □q"]] }] }', '{ letters := "p" }', "{", "m"])
def test_model_error(decider, model):
    """A model has to be one that Lean reads, of sentence letters and orders of boxed formulas."""
    for method in [lambda: decider.satisfied("p", model), lambda: decider.model_tex(model)]:
        with pytest.raises(ValueError):
            method()


def test_sentence_error(decider):
    with pytest.raises(ValueError):
        decider.satisfied("□(p", "{}")


@pytest.mark.parametrize("A", ["□φ → φ", "□p ∧ □q → □(p ∧ q) ≼ □p", "⊡(R ↔ □¬R ≺ □R) → ¬R", "□(□p ≺ □q) → □p ≺ □q",
                               "((□□Π ∧ ¬□Π) → Π) ∧ (Π → □Π) → □Π", "¬(□p ≺ □q) → □(□p → □q) ∨ □p ≺ □q"])
def test_lean(decider, lean, A):
    """The Lean term of a model is one that Lean reads."""
    for model in decider.models_lean(A):
        lean(f"import RTableau\nexample : Tableau.Model := {model}")


def test_model_tex(decider):
    """A model written by hand is drawn, orders and all."""
    decider.model_tex('{ sees := [{ letters := ["φ", "q"], sees := [{}] }, { order := [["□φ"], ["□q", "□r"], ["□⊤"]] }] }')


MANY = " ∧ ".join(f"¬p{i}" for i in range(12))   # 12 branches, each with a letter of its own


def test_lazy(decider):
    """The models are an iterator, the same ones in the same order however they are taken."""
    models = decider.models_lean(MANY)
    assert iter(models) is models
    first = next(models)
    whole = list(decider.models_lean(MANY))
    assert whole[0] == first and len(whole) == len(set(whole)) > 1
    assert [first] + list(models) == whole
    assert list(models) == []
    assert list(decider.models_lean("□(□p → p) → □p")) == []
    assert len(list(decider.models_tex(MANY))) == len(whole)


def test_lazy_between_other_asks(decider):
    """Whatever else is asked while models are still to come, the rest come as they would have."""
    whole = list(decider.models_lean(MANY))
    found = []
    for model in decider.models_lean(MANY):
        assert not decider.satisfied(MANY, model)
        decider.closed("□p → p")
        found.append(model)
    assert found == whole
    # Two taken from in turn each give all of theirs.
    one, other = decider.models_lean(MANY), decider.models_lean("¬p ∧ ¬q")
    pairs = list(zip(one, other))
    assert [a for a, _ in pairs] == whole[:len(pairs)]
    assert [b for _, b in pairs] == list(decider.models_lean("¬p ∧ ¬q"))[:len(pairs)]
    assert list(one) == whole[len(pairs) + 1:]   # zip took one more of `one` than it gave


def test_lazy_parse_error(decider):
    """A sentence that doesn't parse is refused when the models are asked for, not when taken."""
    import pytest
    for ask in decider.models_lean, decider.models_tex:
        with pytest.raises(ValueError):
            ask("□(p")


def test_models_have_no_more_than_they_need(decider):
    """The tableau has two worlds below the first where `p` holds and one where nothing is
    said. One where `p` holds is enough for the sentence to fail."""
    sentence = "¬(◇p ∧ ◇p ∧ ◇⊤) ∨ ◇q"
    models = list(decider.models_lean(sentence))
    assert models == ['{ sees := [\n  { letters := ["p"] } ] }']
    assert not decider.satisfied(sentence, models[0])
    assert decider.satisfied(sentence, "{}") and decider.satisfied(sentence, "{ sees := [{}] }")
    assert list(decider.models_tex(sentence)) == [decider.model_tex(models[0])]
    assert list(decider.models_lean("p ∨ ¬q")) == ['{ letters := ["q"] }']
