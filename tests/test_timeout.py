"""The timeout of a `Decider`: Lean is stopped when it takes longer, and the `Decider` is as it
was, for the next request.

The sentence is of a program that plays a prisoner's dilemma by which of two proofs it finds
first: it says that the program cooperates or defects, if no two of its searches end
together. It is not a theorem, since a search may not end, and its tableau takes much longer
than the second it is given here. That it is not a theorem is known much sooner: `closed`
stops at the tableau's first open branch, and has no timeout to meet.
"""

import os
import time

import pytest

from rtableau import Decider

A, B, C, D = "□(C₁ → C₂)", "□(C₁ → D₂)", "□(D₁ → D₂)", "□(D₁ → C₂)"
PROGRAM = (
    f"⊡((C₁ ↔ {A} ≺ {B} ∧ {C} ≺ {D})"
    f" ∧ (D₁ ↔ {A} ≺ {B} ∧ {D} ≺ {C} ∨ {B} ≺ {A} ∧ {C} ≺ {D} ∨ {B} ≺ {A} ∧ {D} ≺ {C}))"
)
NO_TIES = f"⊡(¬({A} ≼ {B} ∧ {B} ≼ {A}) ∧ ¬({C} ≼ {D} ∧ {D} ≼ {C}))"
SLOW = f"{PROGRAM} ∧ {NO_TIES} → C₁ ∨ D₁"
DEEP = "{ sees := [{ sees := [{ sees := [{ sees := [{}, {}] }, {}] }, {}] }, {}] }"
HANGS = f"""{{ order := [["{C}"], ["{D}"]], sees := [
  {{ letters := ["C₁"], order := [["{A}"], ["{B}"], ["{C}"], ["{D}"]] }} ] }}"""


def test_timeout():
    if "DECIDE_PROVABILITY" not in os.environ:
        pytest.skip("$DECIDE_PROVABILITY is not set to a checkout of the Lean project")
    with Decider(os.environ["DECIDE_PROVABILITY"], timeout=1) as d:
        assert d.closed("□(□p → p) → □p")
        with pytest.raises(TimeoutError):
            d.lean(SLOW)
        assert d.closed("□(□p → p) → □p")
        assert not d.closed("□p → p")
        # Asked again, it is tried again, for as long, and it is not long before it has stopped.
        start = time.monotonic()
        with pytest.raises(TimeoutError):
            d.lean(SLOW)
        assert 1 <= time.monotonic() - start < 1.5
        # Whether it closes takes only its first open branch, which is soon come to.
        assert not d.closed(SLOW)
        # Whatever is asked of the whole tableau.
        for ask in d.models_lean, d.models_tex, d.tex:
            with pytest.raises(TimeoutError):
                ask(SLOW)
            # and what is asked next is answered: nothing is left of what was stopped
            assert d.models_lean("□p → p") == ["{}"]
        assert "prooftree" in d.tex("□p → p")
        # A search for a model on a frame is stopped as a tableau is, where the frame is large;
        # on the frame of two worlds it finds at once the countermodel that the tableau is too
        # large to give.
        with pytest.raises(TimeoutError):
            d.model_on(f"¬({SLOW})", DEEP)
        assert not d.satisfied(SLOW, d.model_on(f"¬({SLOW})", "{ sees := [{}] }"))
        # A model written by hand settles it, with no tableau: at its first world the searches
        # for what follows from cooperating don't end, so the program does neither.
        assert not d.satisfied(SLOW, HANGS)


def test_closed():
    """A `Decider` is stopped where its `with` block ends, and has nothing to ask after."""
    if "DECIDE_PROVABILITY" not in os.environ:
        pytest.skip("$DECIDE_PROVABILITY is not set to a checkout of the Lean project")
    with Decider(os.environ["DECIDE_PROVABILITY"]) as d:
        running = d._proc
        assert d.closed("□(□p → p) → □p")
    assert running.poll() is not None
