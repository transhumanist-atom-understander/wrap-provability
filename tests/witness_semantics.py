"""A check of the decider's tableaux for sentences with witness comparisons, that needs nothing
from it but its sentence: `theorem` decides a sentence from Guaspari and Solovay's models of
R⁻, by brute force, and a tableau closes exactly when it says so.

And a check of what the decider says holds in a model, that needs nothing from it at all:
`satisfied` works that out again, from what it is for a formula to hold at a world.
"""

import functools
import itertools
import json
import re


def sentence(tableau):
    """The sentence of the Lean file `tableau`, as nested tuples of a constructor's name and
    its arguments: `("imp", ("box", 0, ("atom", "p")), ("bot",))` for `□p → ⊥`, and
    `("box", 1, ("atom", "p"))` for `□₁p`, a box having the number of its system, which is 0 for
    the box written with none."""
    tokens = re.findall(r'"(?:[^"\\]|\\.)*"|[()]|\.\w+|\d+', re.search(r"^  sentence := (.*)$", tableau, re.M)[1])

    def term():
        match tokens.pop(0):
            case "(":
                name, arguments = tokens.pop(0)[1:], []
                while tokens[0] != ")":
                    arguments.append(term())
                tokens.pop(0)
                return (name, *arguments)
            case ".bot":
                return ("bot",)
            case number if number.isdigit():
                return int(number)
            case letter:
                return ("atom", json.loads(letter))

    return term()


def subformulas(A):
    """`A`'s subformulas, with the boxed formulas its comparisons compare, and `□¬B` for `◇B`."""
    match A:
        case ("prec" | "preceq", a, B, b, C):
            return {A} | subformulas(("box", a, B)) | subformulas(("box", b, C))
        case ("dia", a, B):
            return {A} | subformulas(("box", a, ("neg", B)))
        case _:
            return {A}.union(*(subformulas(B) for B in A[1:] if isinstance(B, tuple)))


# The models of R⁻
#
# A sentence `A` is a theorem of R⁻ iff it holds at the root of every `A`-model: a finite tree,
# each node of which decides the sentence letters, which boxed subformulas of `A` hold there
# (those whose formula holds at every node below), and the order in which they were witnessed, a
# total preorder. Witnessing persists: what holds at a node holds below it, in the same order,
# before what comes to hold there. So `□B ≼ □C` holds where `□B` holds and `□C` doesn't, or isn't
# witnessed before `□B`, and `□B ≺ □C` where `□B` holds and `□C` doesn't, or is witnessed after.
#
# With boxes of several systems, each node is of one system, and `□ₐB` holds at a node if `B`
# holds at every node below it that is of system `a`: the nodes above see it for that system
# and no other. Whatever its system, what holds at a node above is witnessed at it, in the same
# order. A boxed formula is here the pair `(a, B)` of its system and its formula.


def preorders(boxed):
    """The total preorders of `boxed`, each a list of the sets witnessed together, first to
    last."""
    if not boxed:
        yield []
    for size in range(1, len(boxed) + 1):
        for first in itertools.combinations(boxed, size):
            for rest in preorders([B for B in boxed if B not in first]):
                yield [first, *rest]


def theorem(A):
    """Whether `A`, as `sentence` gives it, is a theorem of R⁻. The search decides every boxed
    subformula and every order at every node: it is exponential in the number of boxed
    subformulas, so it is for small sentences."""
    boxed = sorted((B[1:] for B in subformulas(A) if B[0] == "box"), key=repr)
    letters = sorted(B[1] for B in subformulas(A) if B[0] == "atom")

    def holds(B, when, letter):
        """Whether `B` holds at a node: `when[a, C]` is when `□ₐC`, which holds there, was
        witnessed, and `letter[p]` is whether the sentence letter `p` holds there."""
        match B:
            case ("atom", p):
                return letter[p]
            case ("bot",):
                return False
            case ("neg", C):
                return not holds(C, when, letter)
            case ("and", C, D):
                return holds(C, when, letter) and holds(D, when, letter)
            case ("or", C, D):
                return holds(C, when, letter) or holds(D, when, letter)
            case ("imp", C, D):
                return not holds(C, when, letter) or holds(D, when, letter)
            case ("iff", C, D):
                return holds(C, when, letter) == holds(D, when, letter)
            case ("box", a, C):
                return (a, C) in when
            case ("dia", a, C):
                return (a, ("neg", C)) not in when
            case ("prec", a, C, b, D):
                return (a, C) in when and ((b, D) not in when or when[a, C] < when[b, D])
            case ("preceq", a, C, b, D):
                return (a, C) in when and ((b, D) not in when or when[a, C] <= when[b, D])

    @functools.cache
    def node(required, above, system):
        """Whether some model has a node of `system` where the formulas `required` hold, below
        a node where the boxed formulas were witnessed as in `above`, the items of a `when`:
        so the formula of each of those that is of `system` holds at it. It may be taken to
        have, for each `□ₐB` that doesn't hold at it, a node of system `a` just below where
        `B` doesn't hold and `□ₐB` does, and no other node just below."""
        above = dict(above)
        now = max(above.values(), default=0)
        rest = [B for B in boxed if B not in above]
        for size in range(len(rest) + 1):
            for new in itertools.combinations(rest, size):
                for order in preorders(new):
                    when = above | {B: now + 1 + n for n, together in enumerate(order) for B in together}
                    for values in itertools.product([False, True], repeat=len(letters)):
                        letter = dict(zip(letters, values))
                        here = [B for a, B in above if a == system]
                        if all(holds(B, when, letter) for B in (*required, *here)) and all(
                            node((("neg", B), ("box", a, B)), tuple(sorted(when.items(), key=repr)), a)
                            for a, B in boxed
                            if (a, B) not in when
                        ):
                            return True
        return False

    return not node((("neg", A),), (), 0)


# One model
#
# A model as the decider has one, a Lean term: here a dict of a world's `letters`, its `order`,
# lists of pairs `(a, B)` for the boxed formulas `□ₐB` witnessed together, and the worlds it
# `sees` just below it, each such a dict; and its `system`, if that is not 0.

SUBSCRIPTS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


def box(a, symbol="□"):
    """The box of system `a`, or its diamond: written with its number, if that is not 0."""
    return symbol + (str(a).translate(SUBSCRIPTS) if a else "")


def spelled(A):
    """`A` written as a sentence, with parentheses around every formula of two."""
    match A:
        case ("atom", p):
            return p
        case ("bot",):
            return "⊥"
        case ("neg", B):
            return "¬" + spelled(B)
        case ("box" | "dia", a, B):
            return box(a, "□" if A[0] == "box" else "◇") + spelled(B)
        case ("prec" | "preceq", a, B, b, C):
            return f"({box(a)}{spelled(B)} {'≺' if A[0] == 'prec' else '≼'} {box(b)}{spelled(C)})"
        case (connective, B, C):
            return f"({spelled(B)} {dict(zip(['and', 'or', 'imp', 'iff'], '∧∨→↔'))[connective]} {spelled(C)})"


def term(model):
    """The Lean term for `model`."""
    strings = lambda items: "[" + ", ".join(json.dumps(item, ensure_ascii=False) for item in items) + "]"
    order = "[" + ", ".join(strings(box(a) + spelled(B) for a, B in together) for together in model["order"]) + "]"
    sees = "[" + ", ".join(term(world) for world in model["sees"]) + "]"
    return f"{{ system := {model.get('system', 0)}, letters := {strings(model['letters'])}, order := {order}, sees := {sees} }}"


def satisfied(A, model):
    """Whether `A` holds at the first world of `model`, straight from what that means: a formula
    is asked of the worlds on the way down to one, the first world first."""

    def below(world):
        """The ways down from `world`, to each world below it."""
        for next in world["sees"]:
            yield [next]
            yield from ([next, *rest] for rest in below(next))

    def witnessed(B, way):
        """When `□ₐB` was witnessed on the `way` down, `B` being `(a, B)`: how far down, and
        where in the order of the world there. `None` if it doesn't hold at the end of the
        way."""
        for far in range(len(way)):
            if true(("box", *B), way[: far + 1]):
                order = way[far]["order"]
                return far, next((n for n, together in enumerate(order) if B in together), len(order))

    def true(B, way):
        match B:
            case ("box", a, C):
                return all(true(C, way + rest) for rest in below(way[-1]) if rest[-1].get("system", 0) == a)
            case ("dia", a, C):
                return any(true(C, way + rest) for rest in below(way[-1]) if rest[-1].get("system", 0) == a)
            case ("prec" | "preceq", a, C, b, D):
                c, d = witnessed((a, C), way), witnessed((b, D), way)
                return c is not None and (d is None or (c < d if B[0] == "prec" else c <= d))
            case ("neg", C):
                return not true(C, way)
            case ("atom", p):
                return p in way[-1]["letters"]
            case ("bot",):
                return False
            case (connective, C, D):
                c, d = true(C, way), true(D, way)
                return {"and": c and d, "or": c or d, "imp": not c or d, "iff": c == d}[connective]

    return true(A, [model])
