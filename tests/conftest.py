"""The decider, found at `$DECIDE_PROVABILITY` and started once for the whole run; the tests are
skipped if it isn't set."""

import os
import subprocess

import pytest
from hypothesis import settings

from rtableau import Decider

# No test is timed: the brute force that the decider is checked against takes what it takes.
settings.register_profile("project", deadline=None)
settings.load_profile("project")


@pytest.fixture(scope="session")
def decider():
    if "DECIDE_PROVABILITY" not in os.environ:
        pytest.skip("$DECIDE_PROVABILITY is not set to a checkout of the Lean project")
    with Decider(os.environ["DECIDE_PROVABILITY"]) as d:
        yield d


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
