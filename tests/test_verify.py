"""The verifier: what the tableau decides of each sentence of the lists is proved, that the
theorems are theorems and that the others are not.

`verified` says only that the decision is proved, not which it was: the lists are checked
against the decider where they are written, and here the verifier is asked about the same
sentences. That nothing passes its check that shouldn't is not tested, since it is a theorem,
which Lean checks when the verifier is built.
"""

import os
import time

import pytest

import test_gl
import test_witness
from rtableau import Verifier
from test_timeout import SLOW


@pytest.mark.parametrize("sentence", test_gl.THEOREMS + test_gl.NON_THEOREMS)
def test_gl_sentences(verifier, sentence):
    assert verifier.verified(sentence) is True


@pytest.mark.parametrize("sentence", test_witness.SENTENCES)
def test_sentences_with_comparisons(verifier, sentence):
    assert verifier.verified(sentence) is True


def test_first_open_branch(verifier):
    """A tableau too large to build has its first open branch come to soon, and that is all
    that is checked of a sentence that is not a theorem."""
    assert verifier.verified(SLOW)


@pytest.mark.parametrize("sentence", ["□(p", "p ≺ q", "¬□p ≺ □q", ""])
def test_parse_error(verifier, sentence):
    with pytest.raises(ValueError):
        verifier.verified(sentence)


def test_timeout():
    """A sentence whose tableau is long in the building: Lean is stopped, and the `Verifier` is
    as it was. The tableau is of a model two hundred worlds deep."""
    if "VERIFY_PROVABILITY" not in os.environ:
        pytest.skip("$VERIFY_PROVABILITY is not set to a checkout of the Lean project")
    deep = "¬" + "◇(" * 200 + "⊤" + ")" * 200
    with Verifier(os.environ["VERIFY_PROVABILITY"], timeout=1) as v:
        assert v.verified("□(□p → p) → □p")
        start = time.monotonic()
        with pytest.raises(TimeoutError):
            v.verified(deep)
        assert 1 <= time.monotonic() - start < 1.5
        assert v.verified("□p → p")
        running = v._proc
    assert running.poll() is not None
