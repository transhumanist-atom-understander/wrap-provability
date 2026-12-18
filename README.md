# rtableau

A Python wrapper of
[decide-provability](https://github.com/transhumanist-atom-understander/decide-provability):
tableaux for sentences with witness comparisons, those of Guaspari and Solovay's R⁻, the logic
of Rosser sentences, which is GL (Gödel–Löb provability logic) with `□A ≺ □B` and `□A ≼ □B`.

```python
from rtableau import Decider

with Decider("/path/to/decide-provability") as d:
    parikh = "⊡(Π ↔ □□Π ≺ □Π) → □Π"   # the Parikh sentence is provably provable
    d.closed(parikh)                   # True: its tableau closes, so it is a theorem of R⁻
    print(d.tex(parikh))               # the tableau as a prooftree of the LaTeX package prooftrees
    print(d.sentence_tex(parikh))      # the sentence in LaTeX
    print(d.lean(parikh))              # the tableau as a Lean file
    list(d.models_lean("□p → p"))      # ['{}']: the models of its open branches, as Lean terms
    d.satisfied("□p → p", "{}")        # False: the sentence fails in a model, so it is not a theorem
    d.model_on("¬(□p → p)", "{}")      # '{}': a model of the sentence on a frame, here of one world
```

A box can be that of one of several systems, `□₁A` and `□₂A`, with nothing assumed of how the
systems stand to each other: see [Several systems](#several-systems).

A tableau is spoken of by its sentence. Nothing is kept of it: Lean builds it for each thing
that is asked of it, in well under a tenth of a millisecond for a sentence like these, with
the asking. `closed` has it built only as far as its first open branch, which is as far as it
takes to know that it doesn't close: a sentence that is not a theorem is often known not to be
long before its tableau would be done.

A tableau that doesn't close has open branches, and each describes a countermodel.
`models_lean` gives them as an iterator, from the leftmost branch to the rightmost, with one
model for branches that describe the same, and `models_tex` draws them, in that order. There
are none if the tableau closes. The iterator is lazy: the tableau is built as far as its next
open branch when the next model is taken, and no further. So the first comes as fast as
`closed` answers, and a tableau too large to finish gives the models it comes to:
`next(models, None)` for one, `itertools.islice(models, 5)` for five, `list(models)` for all.
The timeout is for each. Other methods can be called while models are still to come, and the
decider keeps its place; of two such iterators taken from in turn it keeps one place, and
builds again for the other, so finish one first. `countermodel` gives the first model alone,
or `None`. Worlds just below a world that are written the same are given
as one.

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
is not a theorem of R⁻. That needs no tableau, and takes no time to speak of, so a model written
by hand shows a non-theorem whose tableau is too large to build: write the model, and ask
whether the sentence is satisfied by it. `satisfied` takes the sentence first, as every method
does, and the model second. `model_tex` turns the Lean term of a model into its LaTeX tree, and
`models_tex` gives what it makes of each of `models_lean`. Both raise `ValueError` if the
model is not written as one is, or if it has a letter that isn't one or something in an order that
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
shows. It is a record of the tableau, for a reader or for Lean, in the decider's project; Lean
is much slower to read it than to build the tableau, so the wrapper has no use for it.

A `Decider` runs the decider's executable, and talks to it until the `with` block ends: it asks
one thing at a time, on a line, and is answered on a line. It is given
the directory of a checkout of that Lean project, which it builds, with `lake build`, if it is
not built: there is no default. A model is a Lean term, written as a structure is, with the
fields it has: the decider reads that much itself, and no more of Lean. A sentence letter is
any run of characters other than whitespace, parentheses and the connectives, and `tex`,
`sentence_tex`, `models_tex` and `model_tex` print its Greek letters and other such characters as LaTeX
commands, as `pylatexenc` gives them but without the `\ensuremath` it puts around them, which
MathJax doesn't have: `φ` as `\varphi`, and `φx` as `\varphi x`; a letter can be LaTeX to begin
with, `\varphi` or `p_{1}`, and is printed as it is. Lean gives the sentence letters, and is told what
to print for each, so only the letters are turned into LaTeX, and the rest is as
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

A method raises `TimeoutError` if Lean takes longer than that. Nothing stops Lean from outside
short of killing it, so that is what is done: the decider is killed, and run again, which
takes a few hundredths of a second, and the next request finds it as it was, since it keeps
nothing. A sentence whose
tableau is too large can still be settled: a non-theorem by a model written by hand, which
`satisfied` checks with no tableau, and a theorem `A → B` by a lemma `L`, from the tableaux of
`A → L` and `A ∧ L → B`.

## Several systems

Subscript digits straight after a box are the number of the system whose provability it is:
`□₁A` says that system 1 proves `A`, and `□₂A` that system 2 does. `◇` and `⊡` take them too,
and `□`, with none, is the box of a system of its own. They are the proof systems of the agents
of Critch's *Modal Fixpoint Cooperation without Löb's Theorem*, numbered. Each box is a box of
GL, and what one system proves, every system proves that it proves, `□₁A → □₂□₁A`; nothing
else is assumed of them, which is the logic CS of Carlson and Smoryński, as
[the decider's README](https://github.com/transhumanist-atom-understander/decide-provability#several-systems)
sets out.

```python
    d.closed("□₁p → □₂□₁p")           # True: system 2 proves that system 1 proves p
    d.closed("□₁p → □₂p")             # False: but it need not prove p
    d.closed("□₁(□₂p → p) → □₁p")     # False: Löb's theorem is of one system
    d.models_lean("□₁p → □₁□₂p")      # one model: a world of system 1, and one of system 2 below
```

    { sees := [
      { system := 1, letters := ["p"], sees := [
        { system := 2 } ] } ] }

A world of a model is of a system, its `system`, which is 0 if it is left out, the system of
`□`: the worlds above see it for that system, so `□₁A` holds at a world if `A` holds at each
world below it that has `system := 1`. `satisfied` and `model_on` take such models and frames,
and `model_tex` writes the number of a world's system by the arrow to it.

A comparison is of two boxed formulas of whatever systems: `□₁A ≺ □₂B` says that system 1 has a
proof of `A` before system 2 has one of `B`. A comparison written with a system is of two
boxes of that system, written with it or with none, so `□p ≺₁ □q` is `□₁p ≺ □₁q`; the decider
writes it the second way.

```python
    d.closed("□₁p ∧ ¬□₂q → □₃(□₁p ≺ □₂q)")   # True: true before false, and provably, in any system
    d.closed("□₁p ∧ □₂p → □₁p ≼ □₂p")        # False: nothing says whose proof comes first
```

Critch's theorem is that agents who each cooperate if their own system proves that everyone
cooperates if every system proves that everyone does, all cooperate:

```python
    everyone = "A ∧ B ∧ C"
    trusted = f"(□₁({everyone}) ∧ □₂({everyone}) ∧ □₃({everyone}) → {everyone})"
    agents = [f"□₁{trusted} → A", f"□₂{trusted} → B", f"□₃{trusted} → C"]
    d.follows(agents, everyone)        # True
    d.follows(agents[:2], "A ∧ B")     # False: two of them, with nothing known of the third
```

`follows` has premises true and provable, and where the premises and the conclusion have boxes
of several systems, provable in each of those. That is what the theorem needs: with the
agents true, and provable in systems 1 and 2 only, the tableau doesn't close.

## Rules

A `Decider` has every rule on unless it is given one as `False`, and then it decides a weaker
logic. What it proves is proved without that rule, and what its open branches describe is what
the rule is there to exclude: so a theorem is seen to need a rule, and how.

```python
with Decider("/path/to/decide-provability", loeb=False) as k4:
    k4.closed("□p → □□p")                   # True: transitivity is still on
    k4.closed("□(□p → p) → □p")             # False: Löb's theorem needs Löb's rule
    k4.countermodel("□(□p → p) → □p")       # '{ sees := [\n  { back := 1 } ] }': a world that sees itself
    k4.breaks("□(□p → p) → □p", "{ sees := [{ back := 1 }] }")   # {'loeb': 'w₁ sees itself'}
```

| Argument | The rule | A model without it |
|---|---|---|
| `transitive` | axiom 4, `□A → □□A` | a world sees the worlds just below it and no others |
| `loeb` | Löb's rule | a world can see itself, or a world above it: `back := 1`, `back := 2` |
| `persistent` | a comparison that holds is provable | one can hold at a world and not at a world it sees |
| `total` | of two boxed formulas, one of which holds, one is witnessed first, or both together | a comparison and its converse can both fail where its first formula holds |
| `acyclic` | no boxed formulas are each witnessed before the other | comparisons at a world can go round in a circle |

[`docs/rulesets.tex`](docs/rulesets.tex) sets each of these out as a rule, its premises over its
conclusion, with what there is without it; `pdflatex docs/rulesets.tex` typesets it.

Without `loeb` the logic is K4, and without `transitive` as well, K. Without `transitive`
alone it is no logic of models: Löb's axiom has transitivity follow, so the rules are GL's
with one missing, and what they don't prove may be a theorem all the same.

A model is read by the rules, so `satisfied`, `model_on` and `model_tex` take what a `Decider`
with rules off gives. Unless `transitive` and the three rules for comparisons are all on, the
comparisons that hold at a world are written among its `letters`, and an `order` says nothing:

```python
with Decider("/path/to/decide-provability", acyclic=False) as d:
    d.countermodel("¬(□p ≺ □q ∧ □q ≺ □p)")             # '{ letters := ["□p ≺ □q", "□q ≺ □p"] }'
    d.breaks("⊤", '{ letters := ["□p ≺ □q", "□q ≺ □p"] }')
    # {'acyclic': 'at w₀, □p ≺ □q, □q ≺ □p go round in a circle'}
```

Such a model is a description: it has the comparisons that the branch has at each world, and
one that the branch asks nothing of is not written, and fails. `satisfied` raises `ValueError`
for a model that breaks a rule that is on, saying how, except that it doesn't look for `total`,
which a description need not spell out. `breaks` takes a sentence and a model, and gives the
rules that are off that the model breaks, each with what it has that the rule excludes. It
looks at the comparisons of the sentence and those that are written, and counts as holding
what the rules that are on have follow. A countermodel of a theorem, from a `Decider` with
rules off, breaks one of them at least. `model_on` looks for comparisons only with the rules
for them on, and for sentences without them under any rules, on a frame that can have `back`.

`argument`, and so `follows`, `proved` and `flaw`, have premises provable. Without
`transitive` that is not provably provable, so the premises are boxed as deep as the boxes of
the sentences go: `(p ∧ (□p ∧ □□p)) → □□q` from `p` to `□□q`.

## Chains of lemmas

A theorem whose tableau is too large is proved by lemmas, each with a tableau that is not.
`follows` takes premises and a conclusion, and says whether the tableau closes for the
conditional from the premises to the conclusion, with the conjunction of the premises boxdotted:
they are taken to be true and provable, as the definitions of programs are, and theorems. With
boxes of [several systems](#several-systems) in the premises or the conclusion, the conjunction
is boxed for each of them, in place of the boxdot: provable in each.

```python
    d.follows(["p", "p → q"], "q")    # True
    d.follows(["p"], "□p")            # True: the premises are provable
    d.follows([], "□(□p → p) → □p")   # True: with no premises, a theorem
```

`argument` gives that conditional, the sentence that `follows` decides, for what else is to be
asked of it: where a conclusion doesn't follow, the models in which the premises are true and
provable and it fails, or one of those on a frame.

```python
    d.argument(["p"], "q")                                # '(p ∧ □p) → q'
    list(d.models_lean(d.argument(["p"], "q")))           # ['{ letters := ["p"] }']
    d.model_on(f"¬({d.argument(['p'], 'q')})", "{ sees := [{}] }")   # p at both worlds, q at neither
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

Check out the decider. It needs nothing but Lean, and the wrapper runs the executable that it
builds, so nothing is fetched from Python. `lake` is run in the project's directory, so it
must be on the path, as elan installs it.

## Tests

The tests are the project's, not the wrapper's alone. They find the Lean project at
`$DECIDE_PROVABILITY`, and are skipped if it isn't set:

    $ DECIDE_PROVABILITY=/path/to/decide-provability uv run pytest

`tests/test_gl.py` has the decider build tableaux for theorems and non-theorems of GL and checks
that each closes or doesn't, so a sentence is added with its verdict.

`tests/test_witness.py` does the same for sentences with comparisons, theorems of R⁻ and
non-theorems. It also has Lean read the Lean files of some tableaux.

`tests/test_systems.py` does the same for boxes of several systems, with and without
comparisons, and is about how systems are written, the models of their open tableaux, what
holds in a model with worlds of several systems, and Critch's theorem.

`tests/test_chains.py` is about `follows`, `proved` and `flaw`: a chain that proves its
conclusion, and for each way a chain can fail, one that does, which has a flaw.

`tests/test_timeout.py` checks that a `Decider` given no time raises `TimeoutError`, and that
one given a second for a large tableau answers what is asked next, whether or not it was
stopped; and that whether the tableau closes is known all the same, at its first open branch.

`tests/test_frames.py` is about `model_on`. It asks for a model of the negation of each
non-theorem on each of its countermodels, as a frame with letters and orders given, which must
be found, and of each theorem on a few frames, where there must be none.

`tests/test_rules.py` is about the rules that can be turned off: theorems that need each, the
rules as `docs/rulesets.tex` has them, K4
and its models with worlds that see themselves, comparisons that are written, and every
sentence of the three lists asked of each weaker logic, which must prove no more, and whose
models must be models as it reads them, breaking a rule that is off if the sentence is a
theorem.

`tests/test_models.py` is about models. It has the decider check each model that an open
tableau describes, for the non-theorems of the three lists: the sentence must fail in it. And
it checks that the theorems of the three lists have none.
