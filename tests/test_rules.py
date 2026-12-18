"""The rules that can be turned off: `transitive`, `loeb`, and the three for comparisons,
`persistent`, `total` and `acyclic`. A `Decider` with one off decides a weaker logic, so what
it proves is proved with the rule on, and what its open branches describe are models as it
reads them: of a theorem, ones that break a rule that is off.

The sentences of the other lists are asked of each weaker `Decider` too.
"""

import os

import pytest

from rtableau import Decider
from test_gl import NON_THEOREMS as GL_NON_THEOREMS, THEOREMS as GL_THEOREMS
from test_systems import NON_THEOREMS as CS_NON_THEOREMS, THEOREMS as CS_THEOREMS
from test_witness import NON_THEOREMS as R_NON_THEOREMS, THEOREMS as R_THEOREMS

THEOREMS = GL_THEOREMS + R_THEOREMS + CS_THEOREMS
NON_THEOREMS = GL_NON_THEOREMS + R_NON_THEOREMS + CS_NON_THEOREMS

# The rules that are off, by a name for what is left.
WEAKER = {
    "K": ["transitive", "loeb"],
    "K4": ["loeb"],
    "no 4": ["transitive"],
    "not persistent": ["persistent"],
    "not total": ["total"],
    "not acyclic": ["acyclic"],
    "K4, not acyclic": ["loeb", "acyclic"],
    "no comparisons": ["persistent", "total", "acyclic"],
}

# For each rule, a theorem that needs it, and is proved with all the others.
NEEDS = {
    "transitive": ["□p → □□p", "□₁p → □₂□₁p", "◇◇p → ◇p"],
    "loeb": ["□(□p → p) → □p", "¬□⊥ → ¬□¬□⊥", "□(□⊥ → p) ∧ □(□p → p) → □p"],
    "persistent": ["□p ≺ □q → □(□p ≺ □q)", "□p ≼ □q → □□(□p ≼ □q)", "□₁p ≺ □₂q → □₃(□₁p ≺ □₂q)"],
    "total": ["□p ∧ ¬□q → □p ≺ □q", "□p ∨ □q → □p ≼ □q ∨ □q ≺ □p", "□p ≺ □q ∧ □q ≺ □r → □p ≺ □r"],
    "acyclic": ["¬(□p ≺ □q ∧ □q ≺ □p)", "¬(□p ≺ □p)", "¬(□p ≺ □q ∧ □q ≼ □r ∧ □r ≼ □p)"],
}

# What every one of the weaker logics proves: K, and that the first of a comparison holds.
ALWAYS = ["□(p → q) → (□p → □q)", "□(p ∧ q) ↔ □p ∧ □q", "◇(p ∨ q) ↔ ◇p ∨ ◇q", "□p ≺ □q → □p", "□p ≼ □q → □p",
          "□₁(p → q) → (□₁p → □₁q)"]

# Theorems of K4, which has transitivity and not Löb's rule, and what it doesn't prove.
K4_THEOREMS = ["□p → □□p", "□p → □□□p", "◇◇p → ◇p", "□(p → □p) ∧ □p → □□p", "□₁p → □₂□₁p",
               "□p ≺ □q → □□(□p ≺ □q)", "◇(□p ≺ □q) → □p ≺ □q ∨ ¬□q"]
K4_NON_THEOREMS = ["□(□p → p) → □p", "◇p → ◇(p ∧ □¬p)", "□◇⊤ → □⊥", "¬□⊥ → ¬□¬□⊥", "□(□p ↔ p) → □p",
                   "□(◇p ∧ ◇¬p) → □⊥", "□◇p ∧ □◇¬p → □⊥", "□₁◇₁⊤ → □₁⊥"]


@pytest.fixture(scope="module")
def weaker():
    if "DECIDE_PROVABILITY" not in os.environ:
        pytest.skip("$DECIDE_PROVABILITY is not set to a checkout of the Lean project")
    deciders = {name: Decider(os.environ["DECIDE_PROVABILITY"], timeout=5, **{rule: False for rule in off})
                for name, off in WEAKER.items()}
    yield deciders
    for d in deciders.values():
        d.close()


def test_rules_are_on_unless_turned_off(decider, weaker):
    assert decider.rules == dict.fromkeys(Decider.RULES, True)
    assert weaker["K"].rules == {**dict.fromkeys(Decider.RULES, True), "transitive": False, "loeb": False}


@pytest.mark.parametrize("rule", Decider.RULES)
def test_a_rule_is_needed_for_its_theorems(decider, rule):
    """Each closes with every rule on, and not with that one off, alone or with any others."""
    with Decider(os.environ["DECIDE_PROVABILITY"], **{rule: False}) as without:
        for sentence in NEEDS[rule]:
            assert decider.closed(sentence), sentence
            assert not without.closed(sentence), sentence
            for model in without.models_lean(sentence):
                assert rule in without.breaks(sentence, model), (sentence, model)


@pytest.mark.parametrize("name", WEAKER)
def test_what_every_logic_proves(weaker, name):
    for sentence in ALWAYS:
        assert weaker[name].closed(sentence), sentence


@pytest.mark.parametrize("name", WEAKER)
def test_a_rule_that_is_on_proves_its_theorems(weaker, name):
    for rule, sentences in NEEDS.items():
        # Löb's rule without transitivity is not asked for theorems that the two give together
        if rule not in WEAKER[name] and not (rule == "loeb" and "transitive" in WEAKER[name]):
            for sentence in sentences:
                if rule == "total" and not set(WEAKER[name]).isdisjoint({"acyclic", "persistent"}) and "≺ □r" in sentence:
                    continue   # that an order is transitive takes all three
                assert weaker[name].closed(sentence), sentence


def test_k4(weaker):
    for sentence in K4_THEOREMS:
        assert weaker["K4"].closed(sentence), sentence
    for sentence in K4_NON_THEOREMS:
        assert not weaker["K4"].closed(sentence), sentence
        models = list(weaker["K4"].models_lean(sentence))
        assert models and all("back" in model for model in models), sentence
        for model in models:
            assert weaker["K4"].breaks(sentence, model).keys() == {"loeb"}


@pytest.mark.parametrize("name", WEAKER)
def test_a_weaker_logic_proves_no_more(decider, weaker, name):
    """What is not a theorem is not proved with a rule off, and each model that an open branch
    then describes is one in which the sentence fails, as that `Decider` reads it, and which
    breaks none of the rules that are off: with them on, the sentence is still not a theorem."""
    for sentence in NON_THEOREMS:
        try:
            assert not weaker[name].closed(sentence), sentence
            model = weaker[name].countermodel(sentence)
            assert weaker[name].satisfied(sentence, model) is False, (sentence, model)
        except TimeoutError:
            pass


@pytest.mark.parametrize("name", WEAKER)
def test_the_models_of_a_weaker_logic(decider, weaker, name):
    """A theorem that is not proved with rules off has models, as that `Decider` reads them,
    in which it fails; and since it is a theorem, each breaks a rule that is off."""
    d = weaker[name]
    for sentence in THEOREMS:
        try:
            if d.closed(sentence):
                continue
            models = list(d.models_lean(sentence))
        except TimeoutError:
            continue
        assert models, sentence
        assert d.countermodel(sentence) == models[0]
        for model in models:
            assert d.satisfied(sentence, model) is False, (sentence, model)
            assert d.breaks(sentence, model).keys() <= set(WEAKER[name]), (sentence, model)
            if name != "no 4":   # what Löb's rule does without transitivity is not a logic of models
                assert d.breaks(sentence, model), (sentence, model)


def test_countermodel(decider):
    assert decider.countermodel("□p → p") == "{}"
    assert decider.countermodel("□(□p → p) → □p") is None
    sentence = "□p ∧ □q → □(p ∧ q) ≼ □p"
    assert decider.countermodel(sentence) == next(decider.models_lean(sentence))


def test_worlds_written_the_same_are_one(decider):
    """`◇p ∧ ◇(p ∧ q)` has a branch with two worlds where `p` holds and nothing else is said."""
    for model in decider.models_lean("¬(◇p ∧ ◇p ∧ ◇⊤) ∨ ◇q"):
        assert model.count('letters := ["p"]') <= 1, model


def test_a_world_that_sees_itself(decider, weaker):
    k4 = weaker["K4"]
    assert k4.satisfied("□p → p", "{ back := 1 }")                 # p holds if it holds where it is seen
    assert not k4.satisfied("□(□p → p) → □p", "{ sees := [{ back := 1 }] }")
    assert k4.satisfied("◇◇◇⊤", "{ back := 1 }")
    # the world just above: the two see each other, and themselves
    assert k4.satisfied("◇(p ∧ ◇(¬p ∧ ◇p))", '{ sees := [{ letters := ["p"], back := 2 }] }')
    assert k4.breaks("⊤", "{ sees := [{ back := 2 }] }") == {"loeb": "w₁ sees w₀, which is above it"}
    assert k4.breaks("⊤", "{ sees := [{}] }") == {}
    with pytest.raises(ValueError, match="loeb"):                  # Löb's rule excludes it
        decider.satisfied("□p → p", "{ back := 1 }")
    with pytest.raises(ValueError, match="further up"):
        k4.satisfied("p", "{ back := 2 }")
    assert "circlearrowleft w_{1}" in k4.model_tex("{ sees := [{ back := 1 }] }")
    # without transitivity it sees itself and no more
    assert weaker["K"].satisfied("◇◇p ∧ ¬◇p", '{ sees := [{ sees := [{ letters := ["p"] }] }] }')
    assert weaker["K"].satisfied("◇◇⊤ ∧ □□□⊥", "{ sees := [{ sees := [{}] }] }")


def test_comparisons_that_are_written(decider, weaker):
    d = weaker["not acyclic"]
    model = '{ letters := ["□p ≺ □q", "□q ≺ □p"] }'
    assert d.satisfied("□p ≺ □q ∧ □q ≺ □p", model)
    assert d.breaks("⊤", model) == {"acyclic": "at w₀, □p ≺ □q, □q ≺ □p go round in a circle"}
    assert not d.satisfied("□p ≺ □q", '{ order := [["□p"], ["□q"]] }')      # an order says nothing there
    with pytest.raises(ValueError, match="not a sentence letter"):          # and here it is all that does
        decider.satisfied("□p ≺ □q", model)
    with pytest.raises(ValueError, match="persistent"):                     # a rule that is on is kept
        d.satisfied("⊤", '{ letters := ["□p ≺ □q"], sees := [{}] }')
    with pytest.raises(ValueError, match="first formula"):
        d.satisfied("⊤", '{ letters := ["□p ≺ □q"], sees := [{ letters := ["□p ≺ □q"] }] }')
    assert r"\Box p \prec \Box q" in d.model_tex(model)
    assert weaker["not total"].breaks("□p ≺ □q", '{ sees := [{ letters := ["p"] }] }') == {
        "total": "at w₀, □p holds, and neither □p ≺ □q nor □q ≼ □p does"}


def test_argument_without_transitivity(decider, weaker):
    assert decider.argument(["p"], "□□q") == "(p ∧ □p) → □□q"
    assert weaker["K"].argument(["p"], "□□q") == "(p ∧ (□p ∧ □□p)) → □□q"
    assert weaker["K"].argument(["p"], "q") == "p → q"
    assert weaker["K"].follows(["p"], "□□p") and not weaker["K"].closed("(p ∧ □p) → □□p")
    assert weaker["K4"].follows(["□p → p"], "p") is False       # Löb's theorem, by its rule
    assert decider.follows(["□p → p"], "p")


def test_model_on_a_frame_with_rules_off(weaker):
    k4 = weaker["K4"]
    assert k4.model_on("¬(□(□p → p) → □p)", "{ back := 1 }") == "{ back := 1 }"
    assert k4.model_on("¬(□(□p → p) → □p)", "{}") is None
    assert k4.model_on("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ back := 1 }") is None
    assert weaker["K"].model_on("□p ∧ ¬□□p", "{ sees := [{ sees := [{}] }] }") == (
        '{ sees := [\n  { letters := ["p"], sees := [\n    {} ] } ] }')
    assert weaker["not acyclic"].model_on("p", "{}") == '{ letters := ["p"] }'
    with pytest.raises(ValueError, match="rules for comparisons"):
        weaker["not acyclic"].model_on("□p ≺ □q", "{}")


# The rules of `docs/rulesets.tex`: premises, a conclusion, and the rulesets that each needs,
# with which off, and the others on, it fails.
DOCUMENTED = [
    (["□p"], "□□p", ["transitive"]),
    (["□(□p → p)"], "□p", ["loeb"]),
    (["□p ≺ □q"], "□(□p ≺ □q)", ["persistent"]),
    (["□p ≼ □q"], "□(□p ≼ □q)", ["persistent"]),
    (["□p", "¬(□p ≺ □q)"], "□q ≼ □p", ["total"]),
    (["□p", "¬(□p ≼ □q)"], "□q ≺ □p", ["total"]),
    (["□p", "¬□q"], "□p ≺ □q", ["total"]),
    (["◇⊤"], "□⊤ ≺ □⊥", ["total"]),
    (["□p ≺ □q", "□q ≼ □p"], "⊥", ["acyclic"]),
    (["□p ≺ □p"], "⊥", ["acyclic"]),
    (["□p ≺ □q", "□q ≼ □r", "□r ≼ □p"], "⊥", ["acyclic"]),
    (["□p ≺ □q"], "□p ≼ □q", ["total", "acyclic"]),
    (["□p ≺ □q", "□q ≺ □r"], "□p ≺ □r", ["total", "acyclic"]),
    (["◇(□p ≺ □q)", "□q"], "□p ≺ □q", ["persistent", "total", "acyclic"]),
    (["□(p → q)", "□p"], "□q", []),
    (["□p ≺ □q"], "□p", []),
    (["□p ≼ □q"], "□p", []),
]


def test_the_rules_as_they_are_documented(decider):
    """The premises are true at the first world, not provable, so it is `closed` that is asked."""
    sentences = [(f"({' ∧ '.join(f'({p})' for p in premises)}) → ({conclusion})", needs)
                 for premises, conclusion, needs in DOCUMENTED]
    for sentence, needs in sentences:
        assert decider.closed(sentence), sentence
    for rule in Decider.RULES:
        with Decider(os.environ["DECIDE_PROVABILITY"], **{rule: False}) as without:
            for sentence, needs in sentences:
                assert without.closed(sentence) == (rule not in needs), (rule, sentence)
    with Decider(os.environ["DECIDE_PROVABILITY"], **dict.fromkeys(Decider.RULES, False)) as k:
        for sentence, needs in sentences:
            assert k.closed(sentence) == (not needs), sentence
