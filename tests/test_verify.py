"""The verifier: what the tableau decides of each sentence of the lists is proved, that the
theorems are theorems and that the others are not.

`verified` says only that the decision is proved, not which it was: the lists are checked
against the decider where they are written, and here the verifier is asked about the same
sentences. That nothing passes its check that shouldn't is not tested, since it is a theorem,
which Lean checks when the verifier is built.
"""

import os

import pytest

import test_gl
import test_witness
from rtableau import Verifier
from test_timeout import SLOW

SENTENCES = test_gl.THEOREMS + test_gl.NON_THEOREMS + test_witness.THEOREMS + test_witness.NON_THEOREMS


@pytest.mark.parametrize("sentence", SENTENCES)
def test_verified(verifier, sentence):
    assert verifier.verified(sentence) is True


@pytest.mark.parametrize("sentence", ["□(p", "p ≺ q", "¬□p ≺ □q"])
def test_parse_error(verifier, sentence):
    with pytest.raises(ValueError):
        verifier.verified(sentence)


def path():
    if "VERIFY_PROVABILITY" not in os.environ:
        pytest.skip("$VERIFY_PROVABILITY is not set to a checkout of the Lean project")
    return os.environ["VERIFY_PROVABILITY"]


def test_first_open_branch():
    """A sentence that is not a theorem is verified by its tableau's first open branch, however
    large the tableau: this one's is too large to build."""
    with Verifier(path(), timeout=10) as v:
        assert v.verified(SLOW)


def test_no_time():
    """Given no time, Lean has not answered."""
    with Verifier(path(), timeout=0) as v:
        with pytest.raises(TimeoutError):
            v.verified("□p → p")


def test_after_a_timeout():
    """A sentence whose first open branch is long in the building, two hundred worlds deep: it
    is answered or stopped, and what is asked next is answered."""
    deep = "¬" + "◇(" * 200 + "⊤" + ")" * 200
    with Verifier(path(), timeout=1) as v:
        try:
            v.verified(deep)
        except TimeoutError:
            pass
        assert v.verified("□(□p → p) → □p")
        assert v.verified("□p → p")


def test_closed():
    """A `Verifier` is stopped where its `with` block ends, and stopping it again does nothing."""
    with Verifier(path()) as v:
        assert v.verified("□(□p → p) → □p")
    v.close()
