# rtableau

A Python wrapper of
[decide-provability](https://github.com/transhumanist-atom-understander/decide-provability)
and
[verify-provability](https://github.com/transhumanist-atom-understander/verify-provability):
tableaux for sentences with witness comparisons, those of Guaspari and Solovay's R⁻, the logic
of Rosser sentences, which is GL (Gödel–Löb provability logic) with `□A ≺ □B` and `□A ≼ □B`,
and Lean's proof of what a tableau shows.

```python
from rtableau import Decider, Verifier

with Decider("/path/to/decide-provability") as d:
    parikh = "⊡(Π ↔ □□Π ≺ □Π) → □Π"   # the Parikh sentence is provably provable
    d.closed(parikh)                   # True: its tableau closes, so it is a theorem of R⁻
    print(d.tex(parikh))               # the tableau as a prooftree of the LaTeX package prooftrees
    print(d.sentence_tex(parikh))      # the sentence in LaTeX
    print(d.lean(parikh))              # the tableau as a Lean file
    d.models_lean("□p → p")            # ['{}']: the models of its open branches, as Lean terms
    d.satisfied("□p → p", "{}")        # False: the sentence fails in a model, so it is not a theorem
    d.model_on("¬(□p → p)", "{}")      # '{}': a model of the sentence on a frame, here of one world

with Verifier("/path/to/verify-provability") as v:
    print(v.verify(parikh))            # a Lean file that proves it is a theorem of R⁻, checked by Lean
```

A tableau is spoken of by its sentence. Nothing is kept of it: Lean builds it for each thing
that is asked of it, in well under a millisecond for a sentence like these, where the request
itself takes a few milliseconds.

A tableau that doesn't close has open branches, and each describes a countermodel.
`models_lean` gives them as a list, from the leftmost branch to the rightmost, with one model
for branches that describe the same, and `models_tex` draws them, in that order. The list is
empty if the tableau closes.

```python
    for model in d.models_lean("□p ∧ □q → □(p ∧ q) ≼ □p"):   # Lean terms: here, one
        print(model)
    for model in d.models_tex("□p ∧ □q → □(p ∧ q) ≼ □p"):    # LaTeX trees: here, one
        print(model)
```

    { order := [["□p"], ["□(p ∧ q)"]] }
    \begin{forest}
      for tree={rectangle split, rectangle split horizontal, rectangle split parts=2, inner sep=2pt,
        anchor=text, parent anchor=one south, child anchor=one north, l=12mm, l sep=0pt, s sep=5mm,
        edge={->, >=stealth}}
      [{$w_{0}$\nodepart{two}$\Vdash b_{1} \prec b_{2}$}]
      \node[anchor=north, inner sep=0pt] at ([yshift=-3mm]current bounding box.south) {$b_{1} = \Box p$};
      \node[anchor=north, inner sep=0pt] at ([yshift=-3mm]current bounding box.south) {$b_{2} = \Box (p \land q)$};
    \end{forest}

A tree can be pasted into the body of a document that has `\usepackage{forest}`,
`\usepackage{amssymb}` and `\usetikzlibrary{shapes.multipart}`, as the `prooftree` of `tex` can
into one with `\usepackage{prooftrees}`, which loads `forest` itself. It is `forest` that puts
the worlds where they go, from the sizes of what is typeset by them, so a letter takes the room
that it does in print, however it was typed.
The worlds are drawn as a tree, an arrow from each to the worlds just below it, and stand for
the transitive order that generates. By each world is what holds there: its sentence letters,
and the order in which the boxed formulas that first hold there are witnessed, `≺` between
those witnessed one before the other and `≈` between those witnessed together. The boxed
formulas are long, so they are named `b₁`, `b₂` and so on where the worlds are, and spelled out
below them, which keeps the drawing narrow enough for a page.

## Models

A model is a Lean term, of the decider's type `Tableau.Model`: a world, and the worlds below it.

```python
    model = '''{ sees := [{ order := [["□p"], ["□q"]] },
                         { order := [["□q"], ["□p"]] }] }'''
    d.satisfied("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", model)      # True: it holds in the model
    d.satisfied("¬(◇(□p ≺ □q) ∧ ◇(□q ≺ □p))", model)   # False: so this is not a theorem of R⁻
    print(d.model_tex(model))                            # the model as a LaTeX tree
```

`letters` are the sentence letters that hold at a world, `sees` the worlds just below it, each
such a term, and `order` is for the boxed formulas that first hold at the world, written as in
a sentence: those of a list are witnessed together, before those of the next list, and those in
no list after them all, together. A field that is left out is empty, and `{}` is a world where
no letter holds, with no world below. The tree is read as the transitive order it generates: a
boxed formula holds at a world if its formula holds at every world below it, and is witnessed
at the world where it first holds, after those that held already at the world above; `□A ≺ □B`
holds at a world if `□A` holds there and `□B` doesn't, or was witnessed after it, and `□A ≼ □B`
if `□A` holds there and `□B` doesn't, or wasn't witnessed before it. So the model above has two
worlds below its first, where `□p` and `□q` first hold, in one order at one and the other at
the other.

A model can be looked for, too, on a frame: the worlds are given, as they are below one
another, and `model_on` finds letters and orders for them with which a sentence holds at the
first, or that there are none.

```python
    d.model_on("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ sees := [{}, {}] }")
    # '{ sees := [\n  { order := [["□p"], ["□q"]] },\n  { order := [["□q"], ["□p"]] } ] }'
    d.model_on("◇(□p ≺ □q) ∧ ◇(□q ≺ □p)", "{ sees := [{}] }")   # None: one world below is not enough
```

A frame is written as a model is, and what comes back is a model, a Lean term that `satisfied`
and `model_tex` take, in which the sentence holds, or `None` if the frame has no such model:
the search tries every way the sentence can hold there. So a sentence is shown not to be a
theorem by a model of its negation, on a frame that is guessed, where the tableau is too large
to build; and a sentence that defines its letters, as `⊡(R ↔ □¬R ≼ □R)` does, has those worked
out for the frame.

What the frame has at a world is given of the model. Each of its `letters` is a sentence that
is to hold at that world, so `"p"` says that the letter holds there and `"¬p"` that it doesn't,
and any other sentence can be written there too. Its `order` is to be the order of the boxed
formulas in it. A world with nothing written is left to the search.

```python
    d.model_on("p ∨ q", "{}")                              # '{ letters := ["p"] }'
    d.model_on("p ∨ q", '{ letters := ["¬p"] }')           # '{ letters := ["q"] }'
    d.model_on("□p ≼ □q", '{ order := [["□q"], ["□p"]] }')  # None
```

A frame of a few worlds is searched in a few hundredths of a second, and one of six or seven
can take longer than any timeout, for a long sentence: `model_on` raises `TimeoutError` then,
as a tableau does. What is given is what makes such a search short. A sentence of two programs
that each search for three proofs has its model on a frame of six worlds found in most of a
minute with nothing given, and in a twentieth of a second with the letters of each world.

Every such term is a model of R⁻, [as the decider's README
has it](https://github.com/transhumanist-atom-understander/decide-provability#models), so there
is nothing to check of a model but what holds in it: a sentence that is not `satisfied` by one
is not a theorem of R⁻. That needs no tableau, and takes a few milliseconds, so a model written
by hand shows a non-theorem whose tableau is too large to build: write the model, and ask
whether the sentence is satisfied by it. `satisfied` takes the sentence first, as every method
does, and the model second. `model_tex` turns the Lean term of a model into its LaTeX tree, and
`models_tex` gives what it makes of each of `models_lean`. Both raise `ValueError` if Lean
doesn't read the model, or if it has a letter that isn't one or something in an order that
isn't a boxed formula.

The rules for comparisons are complete for R⁻, as
[the decider's README](https://github.com/transhumanist-atom-understander/decide-provability#witness-comparisons)
sets out: a tableau closes if its sentence is a theorem of R⁻ and doesn't if it is not. A
comparison that fails is traded for its converse, a comparison that holds is traced back to the
world where it came to hold, and a branch also closes on comparisons at a world that go round
in a circle, one of them strict. For a sentence of GL, one with no comparison, the tableau is
GL's.

```python
with Decider("/path/to/decide-provability") as d:
    d.closed("□p ≺ □q ∧ □q ≺ □r → □p ≺ □r")   # True: a theorem of R⁻
    d.closed("□⊤ ≺ □⊥")                       # False: not a theorem of R⁻
```

```python
with Decider("/path/to/decide-provability") as d:
    d.closed("□(□p → p) → □p")   # True: a theorem of GL
    d.closed("□p → p")           # False: not a theorem of GL
```

The Lean file that `lean` gives defines the tableau, as `t`, and says above it which of these it
shows. It is a record of the tableau, for a reader or for Lean. Lean is much slower to read it
than to build the tableau, so a `Decider` has no use for it, and a `Verifier` builds the tableau
from its sentence too, unless it is given the file, with `verify_lean`.

## Verification

That a tableau closes for the theorems of R⁻ and no others is a theorem about the rules, proved
on paper. A `Verifier` has Lean prove what one tableau shows, from the tableau. It is given a
sentence, as a `Decider` is, and returns a Lean file that proves what the sentence's tableau
shows, which Lean has checked.

```python
with Verifier("/path/to/verify-provability") as v:
    print(v.verify("□p ≺ □q → □p"))   # a proof that the sentence is a theorem of R⁻
    v.verify("□⊤ ≺ □⊥")               # a proof that the sentence is not
    v.verify("□p → p")                # and here that it is not a theorem of GL
```

    import RVerify

    -- (□p ≺ □q) → □p is a theorem of R⁻
    noncomputable def t : Tableau := tableau% "□p ≺ □q → □p"

    theorem proof : t.verdict := t.verified

The file is that short because of the verifier's library, [as its README
has it](https://github.com/transhumanist-atom-understander/verify-provability#what-is-proved).
`tableau%` is the tableau that the decider builds for the sentence: the verifier's library has
the decider's, and Lean builds the tableau with it as it reads the file. `t.verdict` is what
the tableau shows, that its sentence is a theorem if the tableau is closed and that it is not if
the tableau is open: of R⁻, and for a sentence with no comparison of GL, `LogicGL` of the Lean
library [`ProvabilityLogic`](https://github.com/FormalizedFormalLogic/ProvabilityLogic). R⁻ is
defined in the verifier, as that GL with Guaspari and Solovay's axioms for comparisons. And
`t.verified` proves it: a closed tableau is read as a derivation of its sentence, in
`ProvabilityLogic`'s sequent calculus for GL, from the theorems of R⁻ that its rules for
comparisons rest on, and an open one has a branch whose model is a model of R⁻ in which the
sentence fails. Lean's kernel builds the derivation or the model from the tableau, and there is
none to build if a rule was not applied as it should be. The comment is what Lean said the
tableau shows, as it built it, and the file checks on its own in the verifier's project.

So the decider's word is not taken for anything: if `verify` returns, the sentence is a
theorem where the comment says so, and is not one where it says that. It raises `ValueError`
if the sentence doesn't parse, and `LeanError`, with Lean's errors, if Lean rejects the proof,
which would be a fault in the decider or in the verifier, unless the tableau is too large.

`verify_lean` checks the tableau of a Lean file instead, as `lean` gives it, and returns the
file with the proof added:

```python
with Decider("/path/to/decide-provability") as d, Verifier("/path/to/verify-provability") as v:
    tableau = d.lean("□p ≺ □q → □p")
    v.verify_lean(tableau)                                      # the file, with `proof`
    v.verify_lean(tableau.replace('(.box "p")', '(.box "q")'))   # LeanError: no rule gives that line
```

That is for a tableau that was written or changed by hand, since Lean is far slower to read a
tableau than to build it: a tableau of three thousand lines is built and checked in a third
of a second, and read from its file in a minute.

A `Verifier` takes some seconds to start, most of it Mathlib, so verify many sentences in one
`with`. A small tableau is built and checked in some hundredths of a second, and a closed one
of some hundreds of lines in a few seconds. An open tableau is checked by one branch, so one of
a hundred thousand lines takes ten seconds, where a closed one of seventeen thousand takes
over a minute. Lean is given as long as it takes, unless the `Verifier` is given a `timeout`,
in seconds: past that the REPL is killed, `TimeoutError` is raised, and the REPL is started
again. A sentence whose tableau is too large to check is settled as one whose tableau
is too large to build is, by a model or by lemmas.

A `Decider` runs the [Lean REPL](https://github.com/augustepoiroux/repl) in the decider's
project, with its library imported, and talks to it until the `with` block ends. It is given
the directory of a checkout of that Lean project, which it builds, with `lake build`, if it is
not built: there is no default. The REPL starts in a second once built. A sentence letter is
any run of characters other than whitespace, parentheses and the connectives, and `tex`,
`sentence_tex`, `models_tex` and `model_tex` print its Greek letters and other such characters as LaTeX
commands, as `pylatexenc` gives them but without the `\ensuremath` it puts around them, which
MathJax doesn't have: `φ` as `\varphi`, and `φx` as `\varphi x`; a letter can be LaTeX to begin
with, `\varphi` or `p_{1}`, and is printed as it is. Lean gives the sentence letters, and the LaTeX as a format
string with a field for each, so only the letters are turned into LaTeX, and the rest is as
Lean has it. `¬ □ ◇ ⊡` bind tightest, then `≺` and `≼`, then `∧`, `∨`, `→`,
`↔`, and what `≺` and `≼` compare must be written as boxed formulas: `□p ≺ □q ∧ r` is
`(□p ≺ □q) ∧ r`, and `¬□p ≺ □q` doesn't parse, but `¬(□p ≺ □q)` does. Each method raises
`ValueError` if its sentence doesn't parse.

A tableau can be very large, so a `Decider` has a timeout, in seconds, for each thing that is
asked of it: a second, unless it is given another, or `None` for as long as it takes.

```python
with Decider("/path/to/decide-provability", timeout=10) as d:
    try:
        d.closed(sentence)
    except TimeoutError:
        ...                        # the tableau took more than ten seconds
    d.closed("□(□p → p) → □p")     # True: the Decider is as it was
```

A method raises `TimeoutError` if Lean takes longer than that. Lean is given the timeout with
the tableau, and stops by itself: it looks at the clock as it builds the tableau, and as it
prints it or takes the models from it, and gives up a few hundredths of a second after its
time has passed, so the next request finds the REPL as it was. Nothing stops Lean from outside
short of killing it, and that is what is done where it doesn't look at the clock, which is in
anything but a tableau, or if it has not stopped a second after the timeout: the REPL is
killed then, and started again, which takes a second more. A sentence whose
tableau is too large can still be settled: a non-theorem by a model written by hand, which
`satisfied` checks with no tableau, and a theorem `A → B` by a lemma `L`, from the tableaux of
`A → L` and `A ∧ L → B`.

## Chains of lemmas

A theorem whose tableau is too large is proved by lemmas, each with a tableau that is not.
`follows` takes premises and a conclusion, and says whether the tableau closes for the
conditional from the premises to the conclusion, with the conjunction of the premises boxdotted:
they are taken to be true and provable, as the definitions of programs are, and theorems.

```python
    d.follows(["p", "p → q"], "q")    # True
    d.follows(["p"], "□p")            # True: the premises are provable
    d.follows([], "□(□p → p) → □p")   # True: with no premises, a theorem
```

A chain of lemmas is a list of pairs, each the premises and the conclusion of a lemma, as
`follows` takes them. `proved` takes the premises of the whole, its conclusion, and the chain,
and says whether the chain proves the one from the other: each lemma's premises are among
those of the whole or the conclusions of the lemmas before it, each lemma follows from its
premises, and the last lemma's conclusion is the conclusion.

```python
    fairbots = ["C₁ ↔ □□C₂ ≼ □(□D₂ ≺ □D₁)", "D₁ ↔ □(□D₂ ≺ □D₁) ≺ □□C₂",
                "C₂ ↔ □□C₁ ≼ □(□D₁ ≺ □D₂)", "D₂ ↔ □(□D₁ ≺ □D₂) ≺ □□C₁"]
    main = "(□□C₁ ∧ □□C₂ ∧ ¬□⊥) → (C₁ ∧ C₂)"
    persists = ["C₁ → □C₁", "C₂ → □C₂"]
    chain = [(fairbots, main),
             (fairbots, persists[0]),
             (fairbots, persists[1]),
             ([main] + persists, "¬□⊥ → C₁")]
    d.proved(fairbots, "¬□⊥ → C₁", chain)        # True
    d.flaw(fairbots, "¬□⊥ → C₁", chain[:3])      # 'the last lemma is not the conclusion: C₂ → □C₂'
```

`flaw` says what is wrong with a chain, the first thing that is, or gives `None` for one that
`proved` accepts. A premise is looked for as it is spelled, so a sentence is best kept in a
variable and written once. A lemma's conclusion is boxdotted where a later lemma has it as a
premise, which is sound because the premises of the whole are: what follows from sentences
that are true and provable is true and provable. So Löb's theorem needs no rule of its own: a
conclusion `g` follows from the premise `□g → g`, and a chain that has shown `□g → g`, the
conclusion from its own provability, ends with the lemma `(["□g → g"], "g")`.

## Setup

Check out the decider. It requires the REPL as a Lake dependency, at the tag for its toolchain,
and builds it as an executable of its own, with the library compiled in, so it is fetched and
built with the project and nothing is fetched from Python;
[`lean-interact`](https://github.com/augustepoiroux/LeanInteract) is pointed at that checkout.
`lake` is run in the project's directory, so it must be on the path, as elan installs it.

Check out the verifier too, if you want to verify: it is the one that needs Mathlib, and its
README says how to build it. It requires the REPL in the same way, and `lean-interact` builds
that where Lake fetched it.

## Tests

The tests are the projects', not the wrapper's alone. They find the Lean projects at
`$DECIDE_PROVABILITY` and `$VERIFY_PROVABILITY`, and those that need one that isn't set are
skipped:

    $ DECIDE_PROVABILITY=/path/to/decide-provability VERIFY_PROVABILITY=/path/to/verify-provability uv run pytest

`tests/test_gl.py` has the decider build tableaux for theorems and non-theorems of GL and checks
that each closes or doesn't, so a sentence is added with its verdict.

`tests/test_witness.py` does the same for sentences with comparisons, theorems of R⁻ and
non-theorems, and checks the tableaux with `tests/witness_semantics.py`, which decides each of
its sentences again from Guaspari and Solovay's models of R⁻, by brute force, and sentences at
random too: the two must agree. That search is exponential, so it is for small sentences. It
also has Lean read the Lean files of some tableaux and print them again, which must give the
file: nothing else reads one.

`tests/test_chains.py` is about `follows`, `proved` and `flaw`: a chain that proves its
conclusion, and for each way a chain can fail, one that does, with the flaw that is found.

`tests/test_timeout.py` gives a `Decider` a second for a tableau that takes much longer, and
checks that it raises `TimeoutError`, whatever was asked of the tableau, and is as it was
after, with the REPL it had; that the sentence is tried again when it is asked again; and that
a request which doesn't stop by itself is killed, with the `Decider` as it was after that too.

`tests/test_frames.py` is about `model_on`. It asks for a model of the negation of each
non-theorem on each of its countermodels, as a frame with letters and orders given, which must
be found, and of each theorem
on frames at random, where there must be none; and for sentences and models at random, it
checks that the model found on a model's frame is one, and that one is found where the model
at random is one, as `tests/witness_semantics.py` has it.

`tests/test_models.py` is about models. It has the decider check each model that an open
tableau describes, for the non-theorems of both lists and for sentences at random: the sentence
must fail in it. It has it check the theorems of both lists in models at random, where each
must hold. And it has `tests/witness_semantics.py` work out again what holds in a model,
straight from what that means, for sentences and models at random: the two must agree.

`tests/test_verify.py` has the verifier prove what the tableau shows of every sentence of the
two lists, and of sentences at random: Lean must accept each, and prove what the decider says
of the sentence. It has it check some large tableaux, and some as Lean files. And it checks
that Lean rejects a tableau with a rule misapplied: a closed branch left open, an open one
closed, a circle of comparisons with no strict one, and a comparison that gives what it
shouldn't.
