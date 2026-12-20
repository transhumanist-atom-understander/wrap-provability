"""The timeout of a `Decider`: Lean is stopped when it takes longer, and the `Decider` is as it
was, for the next request.

The sentence is of a program that plays a prisoner's dilemma by which of two proofs it finds
first: it says that the program cooperates or defects, if no two of its searches end
together. It is not a theorem, since a search may not end, and its tableau is a large one:
whether it is done within the second it is given here is not checked, only that the `Decider`
answers what is asked next. That it is not a theorem is known much sooner: `closed` stops at
the tableau's first open branch.
"""

import os

import pytest

from rtableau import Decider

A, B, C, D = "□(C₁ → C₂)", "□(C₁ → D₂)", "□(D₁ → D₂)", "□(D₁ → C₂)"
PROGRAM = (
    f"⊡((C₁ ↔ {A} ≺ {B} ∧ {C} ≺ {D})"
    f" ∧ (D₁ ↔ {A} ≺ {B} ∧ {D} ≺ {C} ∨ {B} ≺ {A} ∧ {C} ≺ {D} ∨ {B} ≺ {A} ∧ {D} ≺ {C}))"
)
NO_TIES = f"⊡(¬({A} ≼ {B} ∧ {B} ≼ {A}) ∧ ¬({C} ≼ {D} ∧ {D} ≼ {C}))"
SLOW = f"{PROGRAM} ∧ {NO_TIES} → C₁ ∨ D₁"
HANGS = f"""{{ order := [["{C}"], ["{D}"]], sees := [
  {{ letters := ["C₁"], order := [["{A}"], ["{B}"], ["{C}"], ["{D}"]] }} ] }}"""


def path():
    if "DECIDE_PROVABILITY" not in os.environ:
        pytest.skip("$DECIDE_PROVABILITY is not set to a checkout of the Lean project")
    return os.environ["DECIDE_PROVABILITY"]


def test_no_time():
    """Given no time, Lean has not answered, whatever it is asked."""
    with Decider(path(), timeout=0) as d:
        for ask in d.closed, d.lean, d.tex, d.models_lean, d.models_tex, d.sentence_tex:
            with pytest.raises(TimeoutError):
                ask("□p → p")
        with pytest.raises(TimeoutError):
            d.model_on("p", "{}")


def test_after_a_timeout():
    with Decider(path(), timeout=1) as d:
        # Whatever is asked of the whole tableau, it is answered or stopped, and what is asked
        # next is answered: nothing is left of what was stopped.
        for ask in d.lean, d.models_lean, d.models_tex, d.tex:
            try:
                for _ in ask(SLOW):   # the models are worked out as they are taken
                    pass
            except TimeoutError:
                pass
            assert d.closed("□(□p → p) → □p")
            assert not d.closed("□p → p")
        # Whether it closes takes only its first open branch.
        assert not d.closed(SLOW)
        # On the frame of two worlds the search finds a countermodel.
        assert not d.satisfied(SLOW, d.model_on(f"¬({SLOW})", "{ sees := [{}] }"))
        # A model written by hand settles it, with no tableau: at its first world the searches
        # for what follows from cooperating don't end, so the program does neither.
        assert not d.satisfied(SLOW, HANGS)


def test_closed():
    """A `Decider` is stopped where its `with` block ends, and stopping it again does nothing."""
    with Decider(path()) as d:
        assert d.closed("□(□p → p) → □p")
    d.close()
