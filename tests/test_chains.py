"""Chains of lemmas: `follows`, which is `closed` of the conditional from boxdotted premises,
and `flaw` and `proved`, which check that each lemma of a chain follows from premises proved
before it and that the chain ends with its conclusion."""

# FairBot vs FairBot by simultaneous search, with the lemma the decider needs
FAIRBOTS = [
    "C₁ ↔ □□C₂ ≼ □(□D₂ ≺ □D₁)",
    "D₁ ↔ □(□D₂ ≺ □D₁) ≺ □□C₂",
    "C₂ ↔ □□C₁ ≼ □(□D₁ ≺ □D₂)",
    "D₂ ↔ □(□D₁ ≺ □D₂) ≺ □□C₁",
]
MAIN = "(□□C₁ ∧ □□C₂ ∧ ¬□⊥) → (C₁ ∧ C₂)"
PERSISTS = ["C₁ → □C₁", "C₂ → □C₂"]
COOPERATE = "¬□⊥ → C₁"
CHAIN = [
    (FAIRBOTS, MAIN),
    (FAIRBOTS, PERSISTS[0]),
    (FAIRBOTS, PERSISTS[1]),
    ([MAIN] + PERSISTS, COOPERATE),
]


def test_follows(decider):
    assert decider.follows(["p", "p → q"], "q")
    assert decider.follows(["p"], "□p")
    assert not decider.follows(["p"], "q")
    assert decider.follows(FAIRBOTS, MAIN)


def test_follows_with_no_premises(decider):
    assert decider.follows([], "□(□p → p) → □p")
    assert not decider.follows([], "□p → p")


def test_loeb_as_a_lemma(decider):
    # a conclusion that follows from its own provability is proved by a lemma of its own
    assert decider.proved(["□p → p"], "p", [(["□p → p"], "p")])


def test_proved(decider):
    assert decider.flaw(FAIRBOTS, COOPERATE, CHAIN) is None
    assert decider.proved(FAIRBOTS, COOPERATE, CHAIN)


def test_a_premise_that_is_not_proved(decider):
    chain = [CHAIN[0], CHAIN[3]]
    assert not decider.proved(FAIRBOTS, COOPERATE, chain)
    assert decider.flaw(FAIRBOTS, COOPERATE, chain) == (
        "lemma 2 has a premise that is not proved before it: C₁ → □C₁"
    )


def test_a_premise_that_is_proved_later(decider):
    chain = [CHAIN[3], CHAIN[0], CHAIN[1], CHAIN[2]]
    assert decider.flaw(FAIRBOTS, COOPERATE, chain).startswith("lemma 1 has a premise")


def test_a_lemma_that_does_not_follow(decider):
    chain = [(["p → q"], "q"), (["q"], "□q")]
    assert not decider.proved(["p → q"], "□q", chain)
    assert decider.flaw(["p → q"], "□q", chain) == "lemma 1 does not follow from its premises: q"


def test_a_chain_that_ends_elsewhere(decider):
    assert decider.flaw(FAIRBOTS, COOPERATE, CHAIN[:3]) == "the last lemma is not the conclusion: C₂ → □C₂"
    assert decider.flaw(FAIRBOTS, COOPERATE, []) == "there are no lemmas"
