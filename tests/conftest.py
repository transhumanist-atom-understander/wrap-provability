"""The decider and the verifier, found at `$DECIDE_PROVABILITY` and `$VERIFY_PROVABILITY`, each
started once for the whole run; tests needing one that isn't set are skipped."""

import os

import pytest

from rtableau import Decider, Verifier


def project(variable):
    if variable not in os.environ:
        pytest.skip(f"${variable} is not set to a checkout of the Lean project")
    return os.environ[variable]


@pytest.fixture(scope="session")
def decider():
    with Decider(project("DECIDE_PROVABILITY")) as d:
        yield d


@pytest.fixture(scope="session")
def verifier():
    with Verifier(project("VERIFY_PROVABILITY")) as v:
        yield v
