"""Witness comparison tableaux, built by Lean, and checked by it.

    with Decider(decider) as d:
        d.closed("⊡(Π ↔ □□Π ≺ □Π) → □Π")         # whether its tableau closes, so it is a theorem of R⁻
        d.tex("⊡(Π ↔ □□Π ≺ □Π) → □Π")            # the tableau as a LaTeX prooftree
        d.sentence_tex("⊡(Π ↔ □□Π ≺ □Π) → □Π")   # the sentence in LaTeX
        d.models_tex("□p → p")                    # the models of its open branches as LaTeX trees
        d.models_lean("□p → p")                   # the same models as Lean terms
        d.lean("□p → p")                          # the tableau as a Lean file

        d.satisfied("□p → p", "{}")               # whether the sentence holds in a model: a Lean term
        d.model_tex("{}")                         # the model as a LaTeX tree

    with Verifier(verifier) as v:
        v.verify("⊡(Π ↔ □□Π ≺ □Π) → □Π")         # a Lean proof of what its tableau shows
        v.verify_lean(d.lean("□p → p"))           # the same, of the tableau in a Lean file

The sentences are those of Guaspari and Solovay's R⁻: GL's, with the witness comparisons
`□A ≺ □B` and `□A ≼ □B`. The rules for comparisons are complete for R⁻, so a tableau closes if
its sentence is a theorem of R⁻ and doesn't if it is not; for a sentence of GL the tableau is
GL's. That is proved on paper, of the rules; a `Verifier` has Lean prove, of one sentence, what
its tableau shows.

A model is a Lean term, of the decider's type `Tableau.Model`, and every such term is a model
of R⁻: so a sentence that is not `satisfied` by one is not a theorem, whether the model is one
that a tableau gave or one written by hand, and that check needs no tableau.

`decider` and `verifier` are the directories of checkouts of the Lean projects
`decide-provability` and `verify-provability`; there is no default, each must be given. A
`Decider` builds its project, with `lake build`, and runs the Lean REPL that the project builds
in it, through `lean-interact`, with the project's library imported; after that every request
is fast. A `Verifier` does the same in the verifier's project, with the REPL that the project
requires, and takes some seconds to import its library, most of it Mathlib.
"""

import json
import re
import subprocess
from pathlib import Path

from lean_interact import Command, LeanREPLConfig, LeanServer, LocalProject
from lean_interact.interface import LeanError as REPLError
from pylatexenc.latexencode import unicode_to_latex


def _math(tex):
    """`tex`, a sentence letter as `pylatexenc` gives it, without its `\\ensuremath`s: each is
    its argument, with a space after it if that ends in a command and a letter comes next,
    which would otherwise be read as more of the command's name."""
    def bare(m):
        space = " " if re.search(r"\\[A-Za-z]+$", m[1]) and re.match(r"[A-Za-z]", tex[m.end():]) else ""
        return m[1] + space
    return re.sub(r"\\ensuremath\{((?:[^{}]|\{[^{}]*\})*)\}", bare, tex)


#: What the decider fails with when a tableau's time is up: its `Tableau.outOfTime`.
OUT_OF_TIME = "out of time"

#: The seconds past its timeout that Lean has to stop a tableau itself, before it is killed.
SPARE = 1


def _argument(premises, conclusion):
    """The conditional from the conjunction of `premises`, boxdotted, to `conclusion`, or
    `conclusion` if there are none."""
    if not premises:
        return conclusion
    conjunction = " ∧ ".join(f"({premise})" for premise in premises)
    return f"⊡({conjunction}) → ({conclusion})"


class LeanError(Exception):
    """Lean rejected the source: the message is its errors."""


class Decider(LeanServer):
    """The Lean REPL run in `decide-provability`, at `project`, after `lake build` there, and
    spoken to until the `with` block ends. It imports the project's library, `RTableau`, once,
    at the start, and each request is evaluated where that left it. The REPL is the project's
    own executable, which has the library compiled in: the Lean it evaluates is interpreted,
    but what that calls of the library is not.

    A tableau is spoken of by its sentence, and nothing is kept of it: Lean builds it for each
    thing that is asked of it, which takes a small part of the time the request does. A
    sentence letter is any run of characters other than whitespace, parentheses and the
    connectives, `¬ □ ◇ ⊡` bind tightest, then `≺` and `≼`, which compare boxed formulas, then
    `∧`, `∨`, `→`, `↔`, each associating to the right. Each method raises `ValueError` if its
    sentence doesn't parse.

    `timeout` is how many seconds Lean is given for each thing that is asked of it, by default
    one, and with `None` it is given as long as it takes. A tableau can be very large, so a
    method raises `TimeoutError` if Lean takes longer than that. Lean is given the timeout with
    the tableau, and stops itself: as it builds the tableau, and as it prints it or takes the
    models from it, it looks at the clock, and gives up when the time has passed, some
    hundredths of a second after. The `Decider` is as it was, for the next request. Nothing
    stops Lean from outside but killing it, so that is what is done where it doesn't look at
    the clock, which is anywhere but in a tableau, or if it has not stopped itself a second
    after the timeout: the REPL is killed, and started again, which takes a second more."""

    def __init__(self, project, timeout=1):
        # `LeanServer.__del__` kills the REPL, and would fail for want of `_proc` if the build
        # raised before `LeanServer.__init__` set it, burying the build's error under its own.
        self._proc = None
        self._timeout = timeout
        lean = LocalProject(directory=project, auto_build=False)
        try:
            lean.build(verbose=False)
        except subprocess.CalledProcessError:
            raise LeanError(f"`lake build` in {project} failed: run it there to see why") from None
        super().__init__(LeanREPLConfig(project=lean, local_repl_path=Path(project), build_repl=False))
        self._library = self._run("import RTableau").env

    def _run(self, source, env=None, timeout=None):
        """Lean's reply to the Lean file `source`, or to `source` where the reply with the
        environment `env` left off; raises `LeanError` with Lean's errors. Lean is given
        `timeout` seconds for it, if that is not `None`: past that `lean-interact` kills the
        REPL, so it is started again here, with the library imported, and `TimeoutError` is
        raised. It is raised too if Lean's error is that a tableau's time was up, which Lean
        stopped at by itself."""
        try:
            reply = self.run(Command(cmd=source, env=env), timeout=timeout)
        except TimeoutError:
            self.start()
            self._library = self._run("import RTableau").env
            raise TimeoutError(f"Lean took more than {timeout} seconds, and was stopped") from None
        if isinstance(reply, REPLError):
            raise LeanError(reply.message)
        if errors := reply.get_errors():
            if [m.data for m in errors] == [OUT_OF_TIME]:
                # `lean-interact` has the REPL keep its reply to each request, by the
                # environment it was made in, and give it again for the same request there,
                # without evaluating it: so this timeout would be the reply to the same
                # sentence from now on, at once. The environment that the reply left is the
                # library's again, under a number that nothing has been asked in.
                self._library = reply.env
                raise TimeoutError(f"Lean took more than {self._timeout} seconds, and stopped")
            raise LeanError("\n".join(m.data for m in errors))
        return reply

    def _eval(self, command, spare=0):
        """What `#eval command` prints, where `command` is of a sentence; raises `ValueError`
        with the parse error if the sentence doesn't parse, and `TimeoutError` if Lean takes
        longer than the timeout, or `spare` seconds longer, for a command that Lean stops at
        the timeout itself."""
        timeout = None if self._timeout is None else self._timeout + spare
        try:
            reply = self._run(f"#eval {command}", self._library, timeout)
        except LeanError as e:
            raise ValueError(str(e)) from None
        return "".join(m.data for m in reply.messages if m.severity == "info")

    def _printed(self, command, spare=0):
        """What `command` prints, where it prints a string literal that Lean has quoted, which
        is on one line: the REPL takes time that is quadratic in the lines of what is printed,
        minutes for a tableau of 100,000. `spare` is as for `_eval`."""
        escapes = {"n": "\n", "t": "\t"}
        literal = self._eval(command, spare)
        return re.sub(r"\\(x[0-9a-f]{2}|.)", lambda m: chr(int(m[1][1:], 16)) if len(m[1]) == 3 else escapes.get(m[1], m[1]), literal[1:-1])

    def _decide(self, sentence, show):
        """What the Lean function `show` makes of the tableau for `sentence`, which Lean builds
        for it. Lean is given the timeout, in milliseconds, to stop at by itself, and 0 for
        none, and a second to spare before it is killed."""
        ms = 0 if self._timeout is None else max(1, round(1000 * self._timeout))
        return self._printed(f"Tableau.decide {json.dumps(sentence, ensure_ascii=False)} (String.quote ∘ {show}) (ms := {ms})", SPARE).strip()

    def _latex(self, letters):
        """The sentence letters `letters`, with their Greek letters and other such characters
        as LaTeX commands, as `pylatexenc` gives those: what goes in the fields of the format
        strings that Lean gives LaTeX as. Only the letters are turned into LaTeX here.
        `pylatexenc` gives `φ` as `\\ensuremath{\\varphi}`, and the `\\ensuremath` is taken
        off, since the LaTeX is in math mode already, and MathJax doesn't have it: a space is
        put after the command, if a letter comes after it, so that `φx` is `\\varphi x`."""
        return [_math(unicode_to_latex(a, non_ascii_only=True)) for a in letters]

    def _letters(self, sentence):
        """The sentence letters of `sentence`, as Lean gives them, in LaTeX."""
        return self._latex(self._eval(f"Tableau.letters {json.dumps(sentence, ensure_ascii=False)}").split(" "))

    def _tex(self, sentence, show):
        """The LaTeX that the Lean function `show` makes of the tableau for `sentence`, in a
        LaTeX style, with its sentence letters as `_letters` has them."""
        return self._decide(sentence, f"(·.format {show})").format(*self._letters(sentence))

    def closed(self, sentence):
        """Whether the tableau for `sentence` closes: the sentence is a theorem of R⁻, and of
        GL if it has no comparison, if it does, and not a theorem if it doesn't."""
        return self._decide(sentence, "(toString ·.tree.isClosed)") == "true"

    def follows(self, premises, conclusion):
        """Whether `conclusion` follows from the sentences `premises`: the tableau closes for
        the conditional from their conjunction, boxdotted, to the conclusion, so the premises
        are taken to be true and provable. With no premises, whether `conclusion` is a
        theorem."""
        return self.closed(_argument(premises, conclusion))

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
        return self._tex(sentence, "(fun t s => t.tex s)")

    def sentence_tex(self, sentence):
        """`sentence` in LaTeX, for math mode. No tableau is built for it."""
        return self._eval(f"Tableau.sentenceTex {json.dumps(sentence, ensure_ascii=False)}").format(*self._letters(sentence))

    def models_tex(self, sentence):
        """The models that the open branches of the tableau for `sentence` describe, each as a
        tree of the LaTeX package `forest`, as `model_tex` gives it: a list, the branches from
        left to right, with one model for branches that describe the same, and empty if the
        tableau closes. They are the models of `models_lean`, in that order."""
        printed = self._tex(sentence, '(fun t s => "\\n".intercalate (t.modelsTex s))')
        return [model.strip() for model in printed.split("\n\n") if model.strip()]

    def models_lean(self, sentence):
        """The models that the open branches of the tableau for `sentence` describe, each as a
        Lean term, a model as `satisfied` and `model_tex` take one: a list, the branches from
        left to right, with one model for branches that describe the same, and empty if the
        tableau closes. Each is a countermodel: `sentence` is not `satisfied` by it."""
        printed = self._decide(sentence, '(fun t => "\\n\\n".intercalate t.modelsLean)')
        return printed.split("\n\n") if printed else []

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
        on the way down or in the order of the world where both first held.

        Every such term is a model of R⁻, so a sentence that is not satisfied by one is not a
        theorem of R⁻, and no tableau is built to see it. Raises `ValueError` if the sentence
        doesn't parse, if Lean doesn't read the model, or if it has a letter that isn't one or
        something in an order that isn't a boxed formula."""
        return self._eval(f"Tableau.satisfied {json.dumps(sentence, ensure_ascii=False)} ({model})") == "true"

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
        is given, if it returns `None`. It is given the timeout, as a tableau is, and stops by
        itself. Raises `ValueError` if the sentence doesn't parse, if Lean doesn't read the
        frame, or if it has something for a letter that isn't a sentence or something in an
        order that isn't a boxed formula, and `TimeoutError` if the search takes longer than
        the timeout."""
        ms = 0 if self._timeout is None else max(1, round(1000 * self._timeout))
        found = self._printed(f"Tableau.modelOn {json.dumps(sentence, ensure_ascii=False)} ({frame}) (String.quote ∘ Tableau.Model.lean) (ms := {ms})", SPARE)
        return found or None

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
        letters, _, tex = self._printed(f"Tableau.model ({model}) (String.quote ∘ Tableau.Model.format)").partition("\n")
        return tex.format(*self._latex(letters.split(" "))).strip()

    def lean(self, sentence):
        """The tableau for `sentence` as a Lean file, which defines it as `t` and says, above
        it, what it shows: a record of the tableau, for a reader or for Lean. Lean is much
        slower to read it than to build the tableau, so nothing here does but
        `Verifier.verify_lean`."""
        return self._decide(sentence, "Tableau.lean")


#: What is put after the definition of a tableau `t` for Lean to check: a proof of what the
#: tableau shows.
PROOF = "\ntheorem proof : t.verdict := t.verified\n"

#: What the verifier's `tableau%` begins the parse error of its sentence with.
UNPARSED = "tableau%: "


class Verifier(LeanServer):
    """The Lean REPL run in `verify-provability`, at `project`, after `lake build` there, and
    spoken to until the `with` block ends. It imports the project's library, `RVerify`, once,
    at the start, which takes some seconds, and each sentence is verified where that left it:
    so verify many in one `with`.

    A tableau is spoken of by its sentence, as it is to a `Decider`, and the sentences are
    those a `Decider` takes: the verifier's library has the decider's, and builds the tableau
    with it.

    `timeout` is how many seconds Lean is given for a sentence, and by default it is given as
    long as it takes: a small tableau is built and checked in some hundredths of a second, a
    closed one of some hundreds of lines in a few seconds, and one of many thousands in a
    minute or more. Nothing stops Lean here but killing it, so past the timeout the REPL is
    killed, and started again, with the library imported, and `TimeoutError` is raised."""

    def __init__(self, project, timeout=None):
        # As for a `Decider`: `LeanServer.__del__` would fail for want of `_proc`.
        self._proc = None
        self._timeout = timeout
        lean = LocalProject(directory=project, auto_build=False)
        try:
            lean.build(verbose=False)
        except subprocess.CalledProcessError:
            raise LeanError(f"`lake build` in {project} failed: run it there to see why") from None
        super().__init__(LeanREPLConfig(project=lean, local_repl_path=Path(project, ".lake/packages/REPL")))
        self._library = self._imported()

    def _imported(self):
        """The environment with the library imported."""
        reply = self.run(Command(cmd="import RVerify"))
        if isinstance(reply, REPLError) or reply.get_errors():
            raise LeanError("Lean didn't import RVerify")
        return reply.env

    def _reply(self, source):
        """Lean's reply to `source`, which is to follow the import of the library; raises
        `TimeoutError` past the timeout, after which the REPL is started again."""
        try:
            reply = self.run(Command(cmd=source, env=self._library), timeout=self._timeout)
        except TimeoutError:
            self.start()
            self._library = self._imported()
            raise TimeoutError(f"Lean took more than {self._timeout} seconds, and was stopped") from None
        if isinstance(reply, REPLError):
            raise LeanError(reply.message)
        return reply

    def verify(self, sentence):
        """A Lean file that proves what the tableau for `sentence` shows, checked by Lean: three
        lines, which say what that is, define the tableau as `t`, and prove the theorem
        `proof`. That is that the sentence is a theorem of R⁻ if the tableau is closed, and
        that it is not if the tableau is open, as R⁻ is defined in the verifier, by its axioms
        and rules, and of GL, `LogicGL` of `ProvabilityLogic`, if the sentence has no
        comparison. The first line is what Lean said the tableau shows, as it built it: so if
        nothing is raised, the sentence is a theorem where that line says so, and is not one
        where it says that.

        Lean builds the tableau from the sentence, with the decider's library, which the
        verifier's has, and its kernel checks it: a closed tableau as a derivation, and an open
        one by the model of its first open branch, in which the sentence fails. The file
        checks on its own in the verifier's project. Raises `ValueError` if the sentence
        doesn't parse, `LeanError`, with Lean's errors, if Lean rejects the proof, which it
        does to no tableau that the decider builds unless that is too large for it, and
        `TimeoutError` past the timeout."""
        body = f"noncomputable def t : Tableau := tableau% {json.dumps(sentence, ensure_ascii=False)}\n" + PROOF
        reply = self._reply(body)
        if errors := [m.data for m in reply.get_errors()]:
            if errors[0].startswith(UNPARSED):
                # The errors after it are the proof's, for want of the definition.
                raise ValueError(errors[0].removeprefix(UNPARSED))
            raise LeanError("\n".join(errors))
        claim = "".join(m.data for m in reply.messages if m.severity == "info")
        return f"import RVerify\n\n-- {claim}\n{body}"

    def verify_lean(self, tableau):
        """The Lean file `tableau`, as `Decider.lean` gives it, with a proof of what it shows,
        checked by Lean: the theorem `proof` of `verify`, for the tableau that the file
        defines, whether or not it is the one the decider builds. The file that is returned
        imports `RVerify`, the verifier's library, in place of the decider's, so that it
        checks on its own in the verifier's project. Raises `LeanError`, with Lean's errors, if
        Lean rejects the proof: a rule was not applied as it should be. Raises `TimeoutError`
        past the timeout. Lean takes much longer to read a tableau than to build it, a minute
        for one of three thousand lines, so this is for a tableau that was written or changed
        by hand, and `verify` for the decider's."""
        body = tableau.removeprefix("import RTableau\n") + PROOF
        if errors := self._reply(body).get_errors():
            raise LeanError("\n".join(m.data for m in errors))
        return "import RVerify\n" + body
