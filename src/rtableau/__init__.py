"""Witness comparison tableaux, built by Lean.

    with Decider(decider) as d:
        d.closed("⊡(Π ↔ □□Π ≺ □Π) → □Π")         # whether its tableau closes, so it is a theorem of R⁻
        d.tex("⊡(Π ↔ □□Π ≺ □Π) → □Π")            # the tableau as a LaTeX prooftree
        d.sentence_tex("⊡(Π ↔ □□Π ≺ □Π) → □Π")   # the sentence in LaTeX
        d.models_tex("□p → p")                    # the models of its open branches as LaTeX trees
        d.models_lean("□p → p")                   # the same models as Lean terms
        d.lean("□p → p")                          # the tableau as a Lean file

        d.countermodel("□p → p")                  # the first of them alone
        d.satisfied("□p → p", "{}")               # whether the sentence holds in a model: a Lean term
        d.model_tex("{}")                         # the model as a LaTeX tree

The sentences are those of Guaspari and Solovay's R⁻: GL's, with the witness comparisons
`□A ≺ □B` and `□A ≼ □B`. The rules for comparisons are complete for R⁻, so a tableau closes if
its sentence is a theorem of R⁻ and doesn't if it is not; for a sentence of GL the tableau is
GL's.

Subscript digits straight after a box are the number of the system whose provability it is,
`□₁A` and `□₂A`, with `□` the box of a system of its own, and nothing is assumed of how the
systems stand to each other: each is a box of GL, and `□₁A → □₂□₁A`. A comparison is of two
boxed formulas of whatever systems, and one written with a system, `□A ≺₁ □B`, of two of that
system.

A model is a Lean term, of the decider's type `Tableau.Model`, and every such term is a model
of R⁻: so a sentence that is not `satisfied` by one is not a theorem, whether the model is one
that a tableau gave or one written by hand, and that check needs no tableau.

A `Decider` can have rules off, `Decider(decider, loeb=False)`, and then decides a weaker
logic, whose open branches describe what the rule excludes: `breaks` says which rules a model
breaks.

`decider` is the directory of a checkout of the Lean project `decide-provability`; there is no
default, it must be given. A `Decider` builds the project, with `lake build`, and runs the
executable that the project builds, which answers what it is asked, a line of JSON for each.
"""

import json
import queue
import re
import subprocess
import threading
from pathlib import Path

from pylatexenc.latexencode import unicode_to_latex


def _math(tex):
    """`tex`, a sentence letter as `pylatexenc` gives it, without its `\\ensuremath`s: each is
    its argument, with a space after it if that ends in a command and a letter comes next,
    which would otherwise be read as more of the command's name."""
    def bare(m):
        space = " " if re.search(r"\\[A-Za-z]+$", m[1]) and re.match(r"[A-Za-z]", tex[m.end():]) else ""
        return m[1] + space
    return re.sub(r"\\ensuremath\{((?:[^{}]|\{[^{}]*\})*)\}", bare, tex)


class LeanError(Exception):
    """The decider could not be built, or stopped without an answer."""


class Decider:
    """The decider of `decide-provability`, at `project`, after `lake build` there: the
    executable that the project builds, run and spoken to until the `with` block ends, or
    `close` is called. It is asked one thing at a time, on a line, and answers on a line.

    A tableau is spoken of by its sentence, and nothing is kept of it: Lean builds it for each
    thing that is asked of it. A sentence letter is any run of characters other than
    whitespace, parentheses and the connectives, `¬ □ ◇ ⊡` bind tightest, then `≺` and `≼`,
    which compare boxed formulas, then `∧`, `∨`, `→`, `↔`, each associating to the right.
    Subscript digits straight after `□`, `◇` or `⊡` are the number of its system, and those
    straight after `≺` or `≼` the system of the two boxes it compares. Each method raises
    `ValueError` if its sentence doesn't parse.

    `timeout` is how many seconds Lean is given for each thing that is asked of it, by default
    one, and with `None` it is given as long as it takes. A tableau can be very large, so a
    method raises `TimeoutError` if Lean takes longer than that. Nothing stops Lean from
    outside but killing it, so that is what is done: the decider is killed, and started again,
    which takes a few hundredths of a second, and the `Decider` is as it was, for the next
    request.

    The rest are the rules, each on unless it is given as `False`, and a `Decider` with one off
    decides a weaker logic: what its tableaux close for is proved without that rule, and what
    their open branches describe is what the rule is there to exclude. `transitive` is axiom
    4, `□A → □□A`: a world sees what the worlds it sees see. `loeb` is Löb's rule: no world
    sees itself. The other three are of comparisons. `persistent`: one that holds is provable.
    `total`: one that fails, with its first formula holding, has its converse hold, so of two
    boxed formulas one of which holds, one is witnessed first, or both together. `acyclic`: no
    two boxed formulas are each witnessed before the other, nor any more go round so.

    A model is read by the rules too. Without `transitive` a world sees the worlds just below
    it and no others. Without `loeb`, a world can have `back := 1`, and sees itself, or
    `back := 2`, and sees the world just above it, and so on up. And unless `transitive` and
    the three rules for comparisons are all on, the comparisons that hold at a world are
    written among its `letters`, as in a sentence, and its `order` says nothing: what an open
    branch gives is then a description, with the comparisons it has at each world and no
    others. `breaks` says which of the rules that are off such a model breaks."""

    RULES = ("transitive", "loeb", "persistent", "total", "acyclic")

    def __init__(self, project, timeout=1, *, transitive=True, loeb=True, persistent=True, total=True,
                 acyclic=True):
        self._timeout = timeout
        rules = dict(transitive=transitive, loeb=loeb, persistent=persistent, total=total, acyclic=acyclic)
        self.rules = {rule: bool(on) for rule, on in rules.items()}
        self._proc = None
        try:
            subprocess.run(["lake", "build"], cwd=project, check=True, capture_output=True)
        except subprocess.CalledProcessError:
            raise LeanError(f"`lake build` in {project} failed: run it there to see why") from None
        self._decider = Path(project, ".lake", "build", "bin", "decider")
        self._start()

    def __enter__(self):
        return self

    def __exit__(self, *exception):
        self.close()

    def __del__(self):
        self.close()

    def close(self):
        """Stops the decider. Nothing can be asked after."""
        if self._proc is not None:
            self._proc.kill()
            self._proc.wait()
            self._reader.join(timeout=1)   # it stops when the decider has: the pipe ends
            for pipe in self._proc.stdin, self._proc.stdout:
                pipe.close()
            self._proc = None

    def _start(self):
        """Runs the decider, with a thread that reads what it answers: reading is what can't
        be given a timeout, and taking from a queue can."""
        self._stream = None   # the models that the decider is in the middle of giving, if any
        self._proc = subprocess.Popen([self._decider], stdin=subprocess.PIPE, stdout=subprocess.PIPE, encoding="utf-8")
        self._answers = queue.Queue()

        def read(out, answers):
            try:
                for line in out:
                    answers.put(line)
            except ValueError:
                pass   # closed under it, by `close`
            answers.put("")   # it has stopped

        self._reader = threading.Thread(target=read, args=(self._proc.stdout, self._answers), daemon=True)
        self._reader.start()

    def _ask(self, ask, **of):
        """What the decider answers when asked `ask` of what is in `of`: a `sentence`, a
        `model`, the `latex` of letters. Raises `ValueError` with what it says is wrong with
        the sentence or the model as written, and `TimeoutError` if it takes longer than the
        timeout: it is killed then, and started again."""
        return self._answer(ask, **of)["ok"]

    def _each(self, ask, **of):
        """What the decider answers to `ask`, where that is things given one at a time: each as
        it is taken, the decider working out no more than has been taken. The decider keeps its
        place in the last such thing it was asked for, whatever else it is asked meanwhile; if
        it was asked for another, or was stopped, it is asked again for the ones not yet given."""
        this, given = object(), 0
        while True:
            if self._stream is this:
                answer = self._answer("next")
            else:
                self._stream = this
                answer = self._answer(ask, skip=given, **of)
            if "done" in answer:
                self._stream = None
                return
            given += 1
            yield answer["ok"]

    def _answer(self, ask, **of):
        """The decider's answer to `ask`, as it gives it: with `ok`, or `done`."""
        self._proc.stdin.write(json.dumps({"ask": ask, "rules": self.rules, **of}, ensure_ascii=False) + "\n")
        self._proc.stdin.flush()
        try:
            answer = self._answers.get(timeout=self._timeout)
        except queue.Empty:
            answer = None
        if not answer:
            self.close()
            self._start()
            if answer is None:
                raise TimeoutError(f"Lean took more than {self._timeout} seconds, and was stopped")
            raise LeanError("the decider stopped without an answer")
        answer = json.loads(answer)
        if "error" in answer:
            raise ValueError(answer["error"])
        return answer

    def _latex(self, letters):
        """What LaTeX has for each of the sentence letters `letters`, with their Greek letters
        and other such characters as LaTeX commands, as `pylatexenc` gives those: what Lean
        is given to print the letters as. Only the letters are turned into LaTeX here.
        `pylatexenc` gives `φ` as `\\ensuremath{\\varphi}`, and the `\\ensuremath` is taken
        off, since the LaTeX is in math mode already, and MathJax doesn't have it: a space is
        put after the command, if a letter comes after it, so that `φx` is `\\varphi x`."""
        return {a: _math(unicode_to_latex(a, non_ascii_only=True)) for a in letters}

    def _tex(self, ask, sentence):
        """The LaTeX that is asked for by `ask` of `sentence`, with its sentence letters as
        `_latex` has them: Lean says what they are, and is then told what to print for each."""
        return self._ask(ask, sentence=sentence, latex=self._latex(self._ask("letters", sentence=sentence)))

    def closed(self, sentence):
        """Whether the tableau for `sentence` closes: the sentence is a theorem of R⁻, and of
        GL if it has no comparison, if it does, and not a theorem if it doesn't."""
        return self._ask("closed", sentence=sentence)

    def argument(self, premises, conclusion):
        """The sentence that says `conclusion` follows from the sentences `premises`, which
        are taken to be true and provable: the conditional to it from their conjunction and
        the box of that, so `(p ∧ □p) → q` from `p` to `q`. Where the premises and the
        conclusion have boxes of several systems, the conjunction is boxed for each of them:
        the premises are provable in each. With no premises, it is `conclusion`. Without the
        rule `transitive`, what is provable is not provably provable, so the conjunction is
        boxed again and again, as deep as the boxes of the sentences are. It is the
        sentence that `follows` decides, for what else is to be asked of it: the models of
        its open branches, or a model of its negation on a frame."""
        return self._ask("argument", premises=list(premises), sentence=conclusion)

    def follows(self, premises, conclusion):
        """Whether `conclusion` follows from the sentences `premises`: the tableau closes for
        their `argument`, so the premises are taken to be true and provable, in each system
        that they and the conclusion have boxes of. With no premises, whether `conclusion`
        is a theorem."""
        return self.closed(self.argument(premises, conclusion))

    def flaw(self, premises, conclusion, lemmas):
        """What is wrong with a chain of lemmas from `premises` to `conclusion`, or `None` if
        nothing is. `lemmas` is a list of pairs, each the premises and the conclusion of a
        lemma, as `follows` takes them. A lemma's premises must each be one of `premises` or
        the conclusion of a lemma before it, spelled the same, the lemma must follow from
        them, and the last lemma's conclusion must be `conclusion`. The flaw is the first
        there is, as a sentence about the lemma, counted from 1."""
        proved = set(premises)
        for n, (given, shown) in enumerate(lemmas, 1):
            for premise in given:
                if premise not in proved:
                    return f"lemma {n} has a premise that is not proved before it: {premise}"
            if not self.follows(given, shown):
                return f"lemma {n} does not follow from its premises: {shown}"
            proved.add(shown)
        if not lemmas:
            return "there are no lemmas"
        if lemmas[-1][1] != conclusion:
            return f"the last lemma is not the conclusion: {lemmas[-1][1]}"
        return None

    def proved(self, premises, conclusion, lemmas):
        """Whether the chain `lemmas` proves `conclusion` from `premises`: it has no `flaw`."""
        return self.flaw(premises, conclusion, lemmas) is None

    def tex(self, sentence):
        """The tableau for `sentence` as a `prooftree` of the LaTeX package `prooftrees`."""
        return self._tex("tex", sentence).strip()

    def sentence_tex(self, sentence):
        """`sentence` in LaTeX, for math mode. No tableau is built for it."""
        return self._tex("sentence_tex", sentence)

    def models_tex(self, sentence):
        """The models that the open branches of the tableau for `sentence` describe, each as a
        tree of the LaTeX package `forest`, as `model_tex` gives it: an iterator, lazy as that
        of `models_lean` is, and of the same models in the same order."""
        latex = self._latex(self._ask("letters", sentence=sentence))
        return (model.strip() for model in self._each("models_tex", sentence=sentence, latex=latex))

    def models_lean(self, sentence):
        """The models that the open branches of the tableau for `sentence` describe, each as a
        Lean term, a model as `satisfied` and `model_tex` take one: an iterator, the branches
        from left to right, with one model for branches that describe the same, and none if
        the tableau closes. Each is a countermodel: `sentence` is not `satisfied` by it.

        The iterator is lazy. The tableau is built as far as its next open branch when the
        next model is taken, and no further, so the first comes as fast as `closed` does, and
        a tableau too large to finish gives the models it comes to: `next(models, None)` for
        one, `itertools.islice(models, 5)` for five, `list(models)` for all. Each is given the
        timeout, and `TimeoutError` is raised from the iterator, which is then done. Anything
        else can be asked of the `Decider` while models are still to come, as each is checked
        with `satisfied`, at no cost. But the decider keeps its place in one tableau only: of
        two iterators taken from in turn, each has it build its tableau again up to where it
        was, at every step, so finish one first. Raises `ValueError` if the sentence doesn't parse,
        here and not from the iterator."""
        self._ask("letters", sentence=sentence)   # so that it is here that it doesn't parse
        return self._each("models_lean", sentence=sentence)

    def countermodel(self, sentence):
        """The model that the first open branch of the tableau for `sentence` describes, from
        the left, as a Lean term, or `None` if the tableau closes: the first of `models_lean`,
        with no more of the tableau built than `closed` has built."""
        return next(self.models_lean(sentence), None)

    def satisfied(self, sentence, model):
        """Whether `sentence` holds in `model`, at its first world. A model is a Lean term of
        the decider's type `Tableau.Model`, a world and the worlds below it:

            { sees := [{ letters := ["p"], order := [["□q"], ["□p", "□r"]] }, {}] }

        `letters` are the sentence letters that hold at the world, `sees` the worlds just below
        it, each such a term, and `order` is for the boxed formulas that first hold at the
        world: those of a list are witnessed together, before those of the next list, and
        those in no list after them all, together. A field left out is empty, and `{}` is a
        world where no letter holds, with none below. The tree is read as the transitive order
        it generates: a boxed formula holds at a world if its formula holds at every world
        below, and `□A ≺ □B` if `□A` holds there and `□B` doesn't, or was witnessed after it,
        on the way down or in the order of the world where both first held. A world with
        `system := 1` is one that the worlds above see for system 1: `□₁A` holds at a world
        if `A` holds at every world below it that is of system 1, and `□A` is about those
        with no `system`.

        Every such term is a model of R⁻, so a sentence that is not satisfied by one is not a
        theorem of R⁻, and no tableau is built to see it. Raises `ValueError` if the sentence
        doesn't parse, if Lean doesn't read the model, or if it has a letter that isn't one or
        something in an order that isn't a boxed formula."""
        return self._ask("satisfied", sentence=sentence, model=model)

    def breaks(self, sentence, model):
        """The rules that are off that `model` breaks, as this `Decider` reads it: a dict from
        the name of each such rule to what the model has that the rule excludes, a sentence
        about its worlds, `w₀` the first and the others numbered on from it, each before the
        worlds below it. It is empty for a model that breaks none, and for any model if every
        rule is on, since `satisfied` doesn't take a model that breaks a rule that is on.

        `transitive` is broken by a world that sees a world that sees a third, which it doesn't
        see; `loeb` by a world with a `back`; `persistent` by a comparison that holds at a
        world and not at one it sees; `acyclic` by comparisons at a world that go round in a
        circle; and `total` by a comparison that fails at a world where its first formula
        holds, and its converse fails too. The comparisons looked at for `total` are those of
        `sentence` and those written in the model. So a countermodel that a `Decider` with
        rules off gives for a theorem is asked which of them it breaks: one at least, since the
        sentence is a theorem with them on. Raises `ValueError` as `satisfied` does."""
        return self._ask("breaks", sentence=sentence, model=model)

    def model_on(self, sentence, frame):
        """A model of `sentence` on the frame of `frame`, as a Lean term, or `None` if the frame
        has none. A frame is a tree of worlds, written as a model is, a Lean term as `satisfied`
        takes one:

            { sees := [{ sees := [{}] }, { letters := ["p", "¬q"] }] }

        The model has those worlds, as they are below one another, with letters and orders for
        which `sentence` holds at the first: it is `satisfied` by it. What the frame has at a
        world is given of the model. Each of its `letters` is a sentence that is to hold there:
        `p` that the letter holds, `¬p` that it doesn't, and any other sentence is as good. Its
        `order` is to be the order of the boxed formulas in it, those of a list together and
        before those of the next, and those in none are left open. A world with nothing
        written is left to the search.

        It is the letters that make a search short. With every letter given at every world, or
        only those that hold, a search that takes a minute takes a tenth of a second or less;
        orders alone, or one world's letters, leave it as long. `None` comes as fast with the
        letters given, and says only that those letters have no model, not that the frame has
        none. And a letter given wrongly is not found out fast: with little else given, the
        search for a model that isn't there is as long as any.

        To see that a sentence is not a theorem, ask for a model of its negation. Lean makes
        the sentence hold a formula at a time, trying each way a formula can hold at a world of
        the frame, so it finds a model if the frame has one, and the frame has none, with what
        is given, if it returns `None`. It is given the timeout that a tableau is. Raises `ValueError` if the sentence doesn't parse, if Lean doesn't read the
        frame, or if it has something for a letter that isn't a sentence or something in an
        order that isn't a boxed formula, and `TimeoutError` if the search takes longer than
        the timeout."""
        return self._ask("model_on", sentence=sentence, model=frame)

    def model_tex(self, model):
        """The model `model`, a Lean term as `satisfied` takes one, as a tree of the LaTeX
        package `forest`, which also needs the package `amssymb` and the TikZ library
        `shapes.multipart`. The worlds are drawn as a tree, `w₀` the first and the others
        numbered on from it, each before the worlds below it, with an arrow from each to the
        worlds just below it; the arrows stand for the transitive order that generates. By
        each world is what holds there: its sentence letters, and the order of the boxed
        formulas that first hold there, `≺` between those witnessed one before the other and
        `≈` between those witnessed together. The boxed formulas are named `b₁`, `b₂` and so
        on there, and spelled out below the worlds. Only what first holds at a world is in its
        order, whatever the model has written there, since nothing else is ordered there.
        Raises `ValueError` as `satisfied` does."""
        return self._ask("model_tex", model=model, latex=self._latex(self._ask("model_letters", model=model))).strip()

    def lean(self, sentence):
        """The tableau for `sentence` as a Lean file, which defines it as `t` and says, above
        it, what it shows: a record of the tableau, for a reader or for Lean. Lean is much
        slower to read it than to build the tableau, so nothing here does."""
        return self._ask("lean", sentence=sentence).strip()
