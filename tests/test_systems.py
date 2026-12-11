"""Boxes of several systems: `□₁A` is provability in system 1, `□₂A` in system 2, and `□A` in
the system with no number. Each is a box of GL, and what one system proves it is proved to
prove by every other, `□₁A → □₂□₁A`: the logic CS of Carlson and Smoryński. A comparison is of
two boxed formulas, of whatever systems.

There are two lists, theorems and non-theorems, and `witness_semantics` decides each sentence
again from the models, by brute force, and sentences at random too; the models that open
tableaux describe, what holds in a model, and the models found on a frame are checked as they
are for one system.
"""

import random

import pytest

from test_frames import frame
from test_models import models
from witness_semantics import satisfied, sentence, term, theorem

THEOREMS = [
    # each box is a box of GL
    "□₁(p → q) → (□₁p → □₁q)",
    "□₁p → □₁□₁p",
    "□₁(□₁p → p) → □₁p",
    "□₂(□₂p → p) → □₂p",
    "◇₁p → ◇₁(p ∧ □₁¬p)",
    # what a system proves, every system proves that it proves
    "□₁p → □₂□₁p",
    "□₁p → □□₁p",
    "□p → □₁□p",
    "□₁p → □₂□₃□₁p",
    "□₁p ∧ □₂p → □₁□₂p ∧ □₂□₁p",
    "□₁□₂p → □₁□₁□₂p",
    "◇₂◇₁p → ◇₁p",
    "□₁⊥ → □₂□₁⊥",
    "◇₂□₁⊥ → □₁⊥ ∨ ◇₂(□₁⊥ ∧ □₂¬□₁⊥)",
    # Löb's theorem for what all the systems prove, which is the box of a system too
    "□₁((□₁p ∧ □₂p) → p) ∧ □₂((□₁p ∧ □₂p) → p) → □₁p ∧ □₂p",
    # a comparison of system 1 is of boxes of system 1
    "□p ≺₁ □q ↔ □₁p ≺ □₁q",
    "□₁p ≼₁ □q ↔ □₁p ≼ □₁q",
    # comparisons, of the boxed formulas of one system and of two: they persist for every system
    "□₁p ≺ □₁q → □₂(□₁p ≺ □₁q)",
    "□₁p ≺ □₂q → □₁(□₁p ≺ □₂q) ∧ □₂(□₁p ≺ □₂q) ∧ □₃(□₁p ≺ □₂q)",
    "□₁p ∧ ¬□₂q → □₁p ≺ □₂q",
    "□₁p ∧ ¬□₂q → □₃(□₁p ≺ □₂q)",
    "□₁p ≺ □₂q → □₁p",
    "□₁p ≺ □₂q ∧ □₂q ≺ □₃r → □₁p ≺ □₃r",
    "□₁p ∨ □₂q → □₁p ≼ □₂q ∨ □₂q ≺ □₁p",
    "¬(□₁p ≺ □₂q ∧ □₂q ≼ □₁p)",
    "◇₂(□₁p ≺ □₁q) ∧ □₁q → □₁p",
    "□₁p ≺ □₂q → □₃(□₂q → □₁p)",
    # Rosser's theorem for system 1, as system 2 sees it
    "⊡₁(R ↔ □₁¬R ≺ □₁R) → (□₁R → □₁⊥)",
    "⊡₁(R ↔ □₁¬R ≺ □₁R) ∧ □₂(R ↔ □₁¬R ≺ □₁R) → □₂(□₁R → □₁⊥)",
    # a sentence that says system 2 refutes it before system 1 proves it: if 1 proves it, 2 is
    # inconsistent or 1 is, and 1 knows as much
    "⊡₁(R ↔ □₂¬R ≺ □₁R) ∧ □₂(R ↔ □₂¬R ≺ □₁R) → (□₁R → □₁⊥ ∨ □₂⊥)",
]

NON_THEOREMS = [
    # nothing is assumed of how the systems stand to each other
    "□₁p → □₂p",
    "□₁p → □p",
    "□p → □₁p",
    "□₁⊥ → □₂⊥",
    "□₂⊥ → □₁⊥",
    "□₁□₂p → □₂p",
    # what a system proves another need not prove that a third proves, or that it does itself
    "□₁p → □₁□₂p",
    "□₁p → □₂□₂p",
    "□₁□₂p → □₂□₁p",
    "◇₁◇₂p → ◇₁p",
    # Löb's theorem is of one system
    "□₁(□₂p → p) → □₁p",
    "□₁(□₂p → p) → □₂p",
    "□₂(□₁p → p) → □₂p",
    # consistency of one says nothing of the other
    "◇₁⊤ → ◇₂⊤",
    "◇₁⊤ → ◇₁◇₂⊤",
    "◇₁⊤ ∧ ◇₂⊤ → ◇₁◇₂⊤",
    "□₁◇₂⊤ → □₁⊥",
    # nor does one system's proof come before the other's
    "□₁p ≺ □₂p",
    "□₁p ∧ □₂p → □₁p ≼ □₂p",
    "□₁p ≼ □₂p → □₂p",
    "□₁p ≺ □₁q → □₂p ≺ □₂q",
    "□₁p ≼ □₂q ∧ □₂q ≼ □₁p → (□₁r → □₂r)",
    "⊡₁(R ↔ □₁¬R ≺ □₁R) → (□₂R → □₂⊥)",
    "⊡₁(R ↔ □₂¬R ≺ □₁R) ∧ □₂(R ↔ □₂¬R ≺ □₁R) → (□₁R → □₁⊥)",
]

SENTENCES = THEOREMS + NON_THEOREMS

# Critch's theorem (Modal Fixpoint Cooperation without Löb's Theorem): three agents, each of
# whom cooperates if its own system proves that everyone cooperates if every system proves
# that everyone does. Then everyone cooperates.
EVERYONE = "(A ∧ B ∧ C)"
TRUSTED = f"(□₁{EVERYONE} ∧ □₂{EVERYONE} ∧ □₃{EVERYONE} → {EVERYONE})"
AGENTS = [f"□₁{TRUSTED} → A", f"□₂{TRUSTED} → B", f"□₃{TRUSTED} → C"]


@pytest.mark.parametrize("A", THEOREMS)
def test_theorems(decider, A):
    assert decider.closed(A) and decider.models_lean(A) == []


@pytest.mark.parametrize("A", NON_THEOREMS)
def test_non_theorems(decider, A):
    """An open branch describes a countermodel, and its negation has a model on that frame."""
    found = decider.models_lean(A)
    assert not decider.closed(A) and found
    for model in found:
        assert not decider.satisfied(A, model)
        assert decider._eval(f"Tableau.model ({model})") == model
        on = decider.model_on(f"¬({A})", model)
        assert on is not None and not decider.satisfied(A, on)
    assert decider.models_tex(A) == [decider.model_tex(model) for model in found]


@pytest.mark.parametrize("A", SENTENCES)
def test_models(decider, A):
    """The lists are right about the models."""
    assert theorem(sentence(decider.lean(A))) == (A in THEOREMS)


@pytest.mark.parametrize("A", THEOREMS)
def test_sound(decider, A):
    """A theorem holds in every model, and its negation has no model on any frame: here, in
    models at random, and on their frames."""
    for model in models(seed=A, count=10, A=sentence(decider.lean(A))):
        assert decider.satisfied(A, term(model))
    for model in models(seed=A, count=3, A=sentence(decider.lean(A))):
        assert decider.model_on(f"¬({A})", term(frame(model))) is None


def sentences(seed, count, depth):
    """`count` sentences with boxes of two systems or three, half of them with a comparison,
    of connectives nested up to `depth` deep, at random."""
    rng = random.Random(seed)
    box = lambda: "□" + rng.choice(["₁", "₁", "₂", "₂", ""])

    def formula(depth):
        kind = rng.random()
        if depth == 0 or kind < 0.15:
            return rng.choice(["p", "q", "⊥", "⊤"])
        if kind < 0.25:
            return f"¬{formula(depth - 1)}"
        if kind < 0.55:
            return f"{box()}{formula(depth - 1)}"
        if kind < 0.75:
            return f"({box()}{formula(depth - 1)} {rng.choice('≺≺≼')} {box()}{formula(depth - 1)})"
        return f"({formula(depth - 1)} {rng.choice('∧∨→→↔')} {formula(depth - 1)})"

    found = []
    while len(found) < count:
        A = formula(depth)
        compares = "≺" in A or "≼" in A
        several = sum(box in A for box in ["□₁", "□₂"]) + bool(A.replace("□₁", "").replace("□₂", "").count("□")) > 1
        if several and compares == (len(found) % 2 == 0) and A.count("□") <= 4 and A not in found:
            found.append(A)
    return found


@pytest.mark.parametrize("A", sentences(seed=1986, count=400, depth=4))
def test_random(decider, A):
    """On sentences at random, the tableau closes for those that hold in every model and for
    no others, and each model of an open branch is one where the sentence fails."""
    B = sentence(decider.lean(A))
    found = decider.models_lean(A)
    assert decider.closed(A) == theorem(B) == (not found)
    assert not any(decider.satisfied(A, model) for model in found)


@pytest.mark.parametrize("A", sentences(seed=1985, count=150, depth=4))
def test_satisfied(decider, A):
    """What holds in a model is what `witness_semantics` says holds in it, and a model that is
    found on a frame is one, and is found where a model at random is one."""
    B = sentence(decider.lean(A))
    for model in models(seed=A, count=4, A=B):
        assert decider.satisfied(A, term(model)) == satisfied(B, model)
        found = decider.model_on(A, term(frame(model)))
        assert found is None or decider.satisfied(A, found)
        assert found is not None or not satisfied(B, model)


def test_by_hand(decider):
    """A world is of a system: the worlds above see it for that one. Here the first world sees
    a world for system 1, where p holds, and below that one for system 2, where it doesn't."""
    model = '{ sees := [{ system := 1, letters := ["p"], sees := [{ system := 2 }] }] }'
    assert decider.satisfied("□₁p ∧ ¬□₂p ∧ ¬□₁□₂p ∧ □□₂p ∧ ◇₂⊤ ∧ □₂□₁⊥", model)
    # □₁⊥ first holds at the second world, which sees none for system 1, and □₂⊥ at the third
    assert decider.satisfied("□₁(□₁⊥ ≺ □₂⊥ ∧ ¬□₂⊥) ∧ □₂(□₁⊥ ≺ □₂⊥ ∧ □₂⊥)", '{ sees := [{ system := 1, sees := [{ system := 2 }] }] }')
    # an order is of the boxed formulas of any system that first hold at its world
    assert decider.satisfied("□₂⊥ ≺ □₁⊥ ∧ □₁⊥ ≺ □⊥", '{ order := [["□₂⊥"], ["□₁⊥"]] }')
    assert decider.model_on("□₁p ∧ ¬□₂p ∧ ◇₁⊤", "{ sees := [{ system := 2 }, { system := 1 }] }") == (
        '{ sees := [\n  { system := 2 },\n  { system := 1, letters := ["p"] } ] }')
    assert decider.model_on("□₁p ∧ ¬□₂p", "{ sees := [{ system := 1 }] }") is None


def test_parse(decider):
    """A system is written straight after its box, diamond or boxdot; `□₀` is `□`; and a
    comparison written with a system is of boxes of that system, written with it or with none."""
    assert decider.sentence_tex("□₁p → ◇₂q ∧ ⊡₁₂r") == r"\Box_{1}p \to (\Diamond_{2}q \land (r \land \Box_{12}r))"
    assert decider.sentence_tex("□₀p") == r"\Box p"
    assert decider.sentence_tex("□p ≺₁ □₁q") == decider.sentence_tex("□₁p ≺ □₁q") == r"\Box_{1}p \prec \Box_{1}q"
    assert decider.sentence_tex("□₁p ≼ □₂q") == r"\Box_{1}p \preccurlyeq \Box_{2}q"
    # a letter may have subscript digits in it, after its first character
    assert decider.sentence_tex("□C₁ ∧ □₂C₁") == r"\Box C_1 \land \Box_{2}C_1"
    for mixed in ["□₂p ≺₁ □q", "□p ≼₁ □₂q", "p ≺₁ □q"]:
        with pytest.raises(ValueError):
            decider.closed(mixed)


def test_tex(decider):
    """A world sees another for a system, in a tableau, and in a model the arrow to a world has
    the world's system by it."""
    tex = decider.tex("□₁p → □₁□₂p")
    assert r"[{0r_{1}1}" in tex and r"[{1r_{2}2}" in tex and r"[{0r_{2}2}" in tex and "0r_{1}2" not in tex
    [model] = decider.models_tex("□₁p → □₁□₂p")
    assert r"[{$w_{1}$\nodepart{two}$\Vdash p$}, edge label={node[midway, right, inner sep=2pt, font=\scriptsize]{$1$}}" in model
    assert decider.models_lean("□₁p → □₁□₂p") == ['{ sees := [\n  { system := 1, letters := ["p"], sees := [\n    { system := 2 } ] } ] }']


def test_lean(decider):
    """The Lean file of a tableau with systems is one that Lean reads, and prints again."""
    for A in ["□₁p → □₁□₂p", "□₁p ≺ □₂q → □₃(□₂q → □₁p)", "□₁p ≼ □₂p → □₂p"]:
        file = decider.lean(A)
        [printed] = decider._run(file + "\n#eval IO.print t.lean").messages
        assert printed.data == file


def test_claim(decider):
    """Boxes of one system are GL's, whatever its number, and those of several are CS's."""
    assert "□₁(□₁p → p) → □₁p is a theorem of GL" in decider.lean("□₁(□₁p → p) → □₁p")
    assert "□₁p ≺ □₁q is not a theorem of R⁻ -/" in decider.lean("□p ≺₁ □q")
    assert "□₁p → □₂□₁p is a theorem of CS" in decider.lean("□₁p → □₂□₁p")
    assert "□₁p → □₂p is not a theorem of CS" in decider.lean("□₁p → □₂p")
    assert "(□₁p ≺ □₂q) → □₁p is a theorem of R⁻ over CS" in decider.lean("□₁p ≺ □₂q → □₁p")


def test_critch(decider):
    """Everyone cooperates, if what the agents are is true and provable in each system, and
    that is what `follows` takes of premises. With one system left not knowing it, they need
    not: the third agent's system may prove anything."""
    everyone = EVERYONE[1:-1]
    assert decider.follows(AGENTS, everyone)
    assert decider.proved(AGENTS, everyone, [(AGENTS, everyone)])
    what = " ∧ ".join(f"({agent})" for agent in AGENTS)
    assert not decider.closed(f"({what}) → {everyone}")
    assert not decider.closed(f"({what}) ∧ □₁({what}) ∧ □₂({what}) → {everyone}")
    assert decider.models_lean(f"({what}) ∧ □₁({what}) ∧ □₂({what}) → {everyone}") == [
        '{ letters := ["A", "B"], sees := [\n  { system := 3 } ] }']
    # and no two of them cooperate for the third's defecting
    assert not decider.follows(AGENTS[:2], "A ∧ B")


def test_follows(decider):
    """Premises are provable in each system that the premises or the conclusion speak of, and
    in the one system if there is one."""
    assert decider.follows(["p"], "□₁p ∧ □₂□₁p")
    assert decider.follows(["p"], "□₁p ∧ □₂p")
    assert decider.follows(["p → □₂q"], "□₁□₁(p → □₂q)")
    assert not decider.follows(["□₁p"], "□₂p")
    assert not decider.follows(["p"], "□₁p ∧ ◇₂⊤")
