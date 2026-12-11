"""The decider, found at `$DECIDE_PROVABILITY` and started once for the whole run; the tests are
skipped if it isn't set. The verifier is found at `$VERIFY_PROVABILITY`, and the tests that
need it are skipped if that isn't set."""

import os
import subprocess

import pytest

from rtableau import Decider, Verifier


@pytest.fixture(scope="session")
def decider():
    if "DECIDE_PROVABILITY" not in os.environ:
        pytest.skip("$DECIDE_PROVABILITY is not set to a checkout of the Lean project")
    with Decider(os.environ["DECIDE_PROVABILITY"]) as d:
        yield d


@pytest.fixture(scope="session")
def verifier():
    if "VERIFY_PROVABILITY" not in os.environ:
        pytest.skip("$VERIFY_PROVABILITY is not set to a checkout of the Lean project")
    return Verifier(os.environ["VERIFY_PROVABILITY"])


@pytest.fixture(scope="session")
def lean():
    """What Lean prints when it reads a file, in the decider's project: for what is said to be
    Lean, a tableau's file or a model's term, to be read by it."""
    if "DECIDE_PROVABILITY" not in os.environ:
        pytest.skip("$DECIDE_PROVABILITY is not set to a checkout of the Lean project")

    def read(file):
        done = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=os.environ["DECIDE_PROVABILITY"],
                              input=file, capture_output=True, encoding="utf-8")
        assert done.returncode == 0, done.stdout + done.stderr
        return done.stdout

    return read
