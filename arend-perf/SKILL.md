---
name: arend-perf
description: Finding and fixing slow Arend typechecking — measuring per-definition times, isolating the expensive step, identifying the cause of a hang from its symptom (missing levels, spelling differences nested in composites, partial upstream caches, WHNF'd implicits, hidden inference errors), recognising when the elaborator is normalizing a large term behind your back, and the fixes that work (opaque `\sfunc` + eval lemma at the right layer, named abbreviations, explicit `=` types, `\lemma` for propositions). Use when a definition or module takes seconds to minutes to check, when `--show-times` lists a definition above ~1s, or before writing a long equational chain over terms built from big definitions.
user-invocable: true
---

# Arend typechecking performance

A slow definition is almost never slow because the proof is long. It is slow because, somewhere, the
elaborator compares two terms, the cheap comparison fails, and it falls back to **normalizing both
sides**. That can unfold definitions you never meant to compute with. The cost depends on what the
terms *unfold to*, not on how big the source text is. A one-line `idp` can take four seconds.

Companion to **arend-quirks** §7 (the `\func` / `\sfunc` / `\lemma` semantics) and **arend-prove**
(cache hygiene). This skill is about locating the expensive comparison and stopping it.

---

## 1. Measure first, and make sure the measurement is real

```bash
arend --serialize --show-times <Module>     # per-definition times, sorted descending
arend --serialize --show-sizes <Module>     # core-term sizes; huge terms are a hint, not a diagnosis
```

Before trusting any timing, rule out two cache artefacts. Both make everything look slow, or make it
look fast when it isn't:

- **Caches that fail to load.** Lines like `Definition … is not loaded` or `Deserialization…` mean
  the `.arc` files are being ignored, so every run rechecks the whole dependency cone. A
  wrapper script that greps out noise can hide these lines, so check the raw output once. Fix with a
  cold `arend -r --serialize`.
- **Caches that do not get invalidated.** Seen with CLI 1.12: after editing module `A`, a run on
  `B` (which imports `A`) reused `B.arc` and did not recheck `B`. To time, or even verify, the
  modules downstream of an edit, delete their `.arc` files by hand first:
  ```bash
  grep -rl "import Path.To.A" src     # then rm the matching bin/**/*.arc
  ```
- **Caches that are partial.** A module with open goals (`{?}`) can be persisted without some of
  its definitions. The sign: `--show-times` on *your* module lists definitions from an upstream
  module, on every run. Those are rechecked from source each time. Worse, any cached definition
  whose *body* calls one of them may hang when merely referenced (§2a, cause C). Serializing your
  own module then produces `Cannot load binary cache for module '<yours>' during definition body
  loading … Definition <Upstream>:<def> is not loaded` in its importers.
- **A run killed by `timeout` while serializing** can leave a broken `.arc`. Trust only results
  from a run that finished, and after a kill prefer a cold `-r --serialize` of the affected cone.
- **Filtered output hides errors.** Name-resolution errors ("Cannot resolve reference") are printed
  *before* the `--- Typechecking` line. A filter that keeps only what follows that line shows a clean
  run, and the definitions that depend on the unresolved name are silently skipped. With
  `--serialize`, check for `1 skipped (had errors)` in the `Persisted` line.
- **Scratch modules with too few imports.** A scratch module that imports only the module under
  test can fail to load caches of modules outside its import cone ("Cannot load binary cache for
  module …"). It then rechecks them from source and the timings are not comparable. Give scratch
  modules the same import header as the real consumer.

## 2. Isolate the expensive step

`--show-times` reports a whole definition. To find the slow step inside it:

1. **Use a scratch module.** Create a temporary `src/Scratch.ard` that imports the cached modules,
   put one experiment per definition in it, and run `arend --show-times Scratch`. Only the scratch
   module is rechecked, so each round takes seconds. Delete the file afterwards.
   - The `Module:Def` positional is meant for this, but on Windows the CLI parses it as a file path
     and crashes (`InvalidPathException: Illegal char <:>`).
2. **Split the chain.** Copy each `*>` segment of the slow proof into its own `\sfunc` with its
   intermediate equation as the type. The times tell you which segment pays.
3. **Shrink the segment.** Keep the expensive step but swap pieces for variables:
   - Replace `pmap f p` by `pmap f q` with `q` a parameter of the same type.
   - Replace a concrete map by a variable of the same type.
   - Replace the step by `idp` on `X = X`.
   Whichever replacement makes it fast names the culprit. If `idp : X = X` is slow while `idp : Y = Y`
   for a subterm `Y` of `X` is fast, the cost is in what `X`'s head unfolds to.
4. **Print the elaborated term:** `arend <Module> -p <Module>:<Def>`. It prints only definitions
   checked in this run, not ones loaded from a cache. Level variables such as `f.{?p1}` mean a
   missing `.{u}` (§2a, cause A). Implicit arguments that show up *normalized* tell you the
   elaborator computed a type by unfolding. Examples are `\Sigma (f : E -> E) (f base = base)` where
   you wrote `X ->* Y`, or `LinearMap {…} { | func => \lam x => BigSum … }` where the declared type was
   `AddGroupHom (ZFree g) (ZFree h)`.

5. **Bisect a hang by stubbing, never by waiting.** Run with `timeout` and stop the run as soon as it
   overruns the time it should take. Then:
   - Replace the body by `{?}`. If the run is now fast, the statement is fine and the body pays.
     If not, the statement itself is slow, usually a composite whose implicit arguments cannot be
     matched.
   - Replace one argument at a time by `{?}`. An argument whose replacement makes the run fast is the
     one whose type is compared expensively.
   - To set a term aside without deleting it, use a block comment `{- … -}`. A second `\where` on the
     same definition does not parse.
   - Pull a suspect subterm into its own typed definition, `\func s … : <the type you expect> =>
     <subterm>`. Keep the statement and body checks separate.
   - Run independent probes as separate scratch modules in parallel.

For a quick look at where a hung run is, take a stack dump with the JDK tools (`jps`/`jstack` live
in the JDK's `bin`, which is often not on `PATH`):
```bash
jps -l | grep <cli.jar>          # PID of the running CLI; kill only that PID, never all java
jstack <PID> > js.txt
awk '/"main"/,/^$/' js.txt | grep "at org.arend" | sed 's/^\s*at //; s/(.*//' | uniq -c
```
Read the frames bottom-up. `DefinitionTypechecker.typecheckFunctionBody → CheckTypeVisitor.visitApp
→ checkResult → CompareVisitor…` means an argument or the body is being compared against an expected
type. `CompareVisitor.visitTuple`/`visitLam`/`visitPath`/`visitAt` deep in the stack means that both
sides have been unfolded into pairs, lambdas and paths. Pointed maps compare as `(map, pointedness
path)` pairs once `∘*` is unfolded, which tells you that a composite's *head comparison failed*. Look
for why (§2a), not for a faster proof.

If you have to look inside the compiler, use Java Flight Recorder:
`java -XX:FlightRecorderOptions:stackdepth=4096 -XX:StartFlightRecording=filename=rec.jfr,settings=profile -jar <cli.jar> …`,
then `jfr print --events jdk.ExecutionSample --stack-depth 4096 rec.jfr`. The default stack depth
(64) cuts off the typechecker frames because normalization recurses deeply. Look for
`CompareVisitor.normalizedCompare` under `CheckTypeVisitor.checkResult`. Breakpoints in `jdb` are
not worth it, because prelude checks hit the same methods first.

## 2a. Identify the cause from the symptom

Most hangs come from a handful of causes, and a cheap probe tells them apart. Run the probes in this
order: each one rules out a cause that would make the later ones misleading.

| Symptom | Probe | Cause |
|---|---|---|
| Everything downstream is slow; `--show-times` lists upstream definitions | read the raw output for `not loaded` / `Cannot load binary cache` | broken or partial cache (§1) |
| A verbatim restatement hangs: `\func t … : <L's exact type> => L …` | `-p` the restatement and look for `.{?p}` levels; add `.{u}` everywhere | **A**: a call without `.{u}`, in the statement *or the call* |
| Fast with a variable, slow with the concrete term | replace the concrete map by a parameter of the same type | **B**: a spelling difference nested inside a composite |
| A lemma is slow only when *used*, even untyped: `\func t (x : T) => L x` hangs | re-prove `L` verbatim in the scratch module and use the copy | **C**: the cached `L` calls a definition missing from an upstream cache |
| Fast statement, slow body that is a chain `p *> q *> r` | type each segment as its own definition | **D**: an inferred middle point or implicit, stored in WHNF |
| Fast but **erroring** after a fix: `Cannot solve equation`, `Cannot infer parameter …` | read the first error in full | **E**: implicit inference across convertible spellings; the error was hidden by the hang |

**A. Missing levels.** This is the most frequent cause and the cheapest to check. If two
occurrences of the same source text carry different level variables, the cheap structural
comparison fails and both sides are normalized. That holds even when the text is identical. Write
`.{u}` on every call of a level-polymorphic definition:
- in the statement and in the body;
- in calls to your *own* where-lemmas (`helper.{u} x y`, not `helper x y`);
- inside the signatures of generic lemmas: `{F : Smash.{u} A B ->* T}`, not `Smash A B`, when the
  callers annotate.

A definition that takes no level arguments rejects `.{u}` with "Too many level arguments". That is a
quick way to learn which ones to leave bare. When a probe with every call annotated is fast and the
original is slow, you have found it. Fix levels first, because the other probes give misleading
results while levels are inferred.

**B. Spelling differences nested in a composite.** An abbreviation `\func Abbr x => Body x` vs. its
body, or a record-field projection `(mk x).f` vs. the value it reduces to, is cheap to compare on its
own (`idp : Abbr x = Body x` takes milliseconds). Nested inside an implicit argument of a composite
`g ∘* f` whose other arguments are *concrete* expensive terms, it is not. When the head comparison
fails, the composite unfolds and the concrete terms are compared by normalization. Probes:
- the same comparison with the concrete outer map replaced by a variable. Fast means it is this cause.
- `idp` on each piece separately. All fast while the whole is slow confirms it.

Fixes:
- Do the spelling change **once, over variables.** Write a generic wrapper lemma that takes the outer
  maps `F G` as variables, states its hypothesis in the caller's spelling, and passes it on to the
  lemma written in the other spelling. Instantiate the wrapper with the concrete maps.
- Or state everything in one spelling. Pick the one used by the definitions you cannot change.

**C. A cached definition that depends on a partial upstream cache.** If an upstream module with goals
was persisted without definition `X`, a cached lemma `L` whose proof calls `X` can hang when you so
much as mention `L`. A typed copy of `L` in your own module is instant. Probe: a minimal module with
`\func t (x : T) => L x` (no type, nothing else). Fix: re-prove the step locally from the upstream
lemma `X` itself, and note that `L` can be used again once the upstream module is complete.

**D. Inferred implicits in chains.** Solutions of implicit arguments are stored in WHNF. A middle
point of `*>`, or the implicit `F`/`G` of a lemma inferred from the expected type, can therefore
arrive *unfolded*, and the next comparison against the original spelling normalizes. Probe: give the
implicit explicitly (`lemma {F} {G} …`) or type the segment as its own definition. Fix: explicit
implicits, or a generic lemma over variables that does the chaining (`inv e1 *> q *> e2` proved once).
This mattered less than levels: check A first.

**E. Hidden inference errors.** Once a hang is fixed, the same term can fail quickly with
`Cannot solve equation  1st: <map …>  2nd: base` or `Cannot infer parameter 'x'`. That happens when
one implicit (a pointed type, say) has to agree with two convertible but differently headed types.
For example, one hypothesis mentions a type through a named abbreviation, and another mentions it
through a map whose declared codomain is the abbreviation's body. The unifier does not unfold to
make them agree. Fix: pass every implicit of the generic lemma
explicitly, the pointed types first and then the maps, each in the spelling used by the hypotheses
you pass.

## 3. What is actually happening

The elaborator compares two terms in two stages:

1. **A structural comparison without normalization.** Same head, same arguments, recursively. This
   is cheap.
2. **If that fails, normalize both sides to WHNF and compare again**, recursively, normalizing at
   every level where the cheap comparison fails.

Two terms can fail the first stage even though they come from identical source text. This was
observed with `degree {suc n} (project b ->*.∘* (boundaryMap (suc n) ->*.∘* include a))`, written
twice. The same text wrapped in a named `\func` passed the first stage at once. Every such failure
costs a normalization of whatever the terms unfold to.

Two more mechanisms feed it:

- **`a = b` without an explicit type** takes its type from `a`. If `a`'s head unfolds to `\new C {…}`,
  for example through a `\cowith` function such as `LinearMap.toLinearMap`, the inferred type can be
  the *singleton* class call `C { | func => <the whole implementation> }`. Later comparisons then
  carry that implementation around.
- **`pmap f p`** reads its endpoint and codomain types off `p` and `f`. Those types can likewise come
  back normalized.
- **Unsolved universe levels.** A call to a level-polymorphic definition without `.{u}` gets a level
  metavariable `?p`. Two occurrences of the same source text then carry different metavariables, the
  structural comparison fails, and both sides are normalized. In one measurement, `idp : t = t` for a
  term `t` built from a few level-polymorphic homomorphisms took 322ms with inferred levels and 6ms
  with `.{u}` written on every call (see 4.6).
- **Recursive definitions at indices with concrete `suc`s.** A definition by recursion on a `Nat` whose
  `suc` clause mentions the recursive call more than once (directly, or through a record component and
  a proof about it, as a functorial action on iterated loop spaces does) unfolds to a term that doubles
  with every concrete `suc` in the index. The same `idp` took 21ms at index `suc (suc n)`, 83ms at three
  `suc`s and 1.3s at four. Indices built by arithmetic such as `n + suc k` produce such `suc`s silently
  (see 4.7).

## 4. Fixes, in order of preference

### 4.1 Make the right layer opaque: `\sfunc` + eval lemma

Find the definition in the middle of the stack whose unfolding is expensive and whose unfolding is
*used in few places*. Make it an `\sfunc`, add an eval lemma, and rewrite only those few places.

```arend
\sfunc degreeMatrix {m g h : Nat} (f : Bouquet (suc m) g ->* Bouquet (suc m) h) : Matrix Int h g
  => mkMatrix \lam b a => degree {m} (Bouquet.project b ->*.∘* (f ->*.∘* Bouquet.include a))
  \where
    \lemma eval {m g h : Nat} (f : Bouquet (suc m) g ->* Bouquet (suc m) h) (b : Fin h) (a : Fin g)
      : degreeMatrix f b a = degree {m} (Bouquet.project b ->*.∘* (f ->*.∘* Bouquet.include a))
      => pmap (\lam (M : Matrix Int h g) => M b a) (\peval degreeMatrix f)
```

Here `degreeHom f = columnAction (degreeMatrix f)`. Before the change, every comparison involving
`degreeHom (boundaryMap (suc n))` normalized through the entire definition of `boundaryMap`. After
it, the CW chain-complex modules went from **2m32s to 7s**. The individual proofs went from 47s, 26s,
25s, 15s and 15s to under 0.2s each. Only seven proofs had relied on the unfolding, and each needed one
`eval` step.

How to choose the layer:

- **Grep the uses of each candidate.** A definition unfolded in hundreds of places is the wrong one
  to hide. In the case above, `columnAction` had one computation rule, `boundaryMap` had about four
  proofs using its body, and `degreeMatrix` had seven.
- **Time the candidates in the scratch module before editing the library.** Define `\sfunc` copies of
  each and rerun the slow experiment. Here an opaque `degreeMatrix` gave 34ms, an opaque
  `boundaryMap` 169ms, and the original 2.2s.
- **Prefer the layer that produces data** (a matrix, an array, a number) over the layer that
  produces a structure (a `\new` record). Hiding the data keeps the record's shape visible, so
  field projections still compute.

The eval lemma is a `\lemma` when the equation is a proposition. That holds for matrices, integers, and
elements of a set. Otherwise use `\sfunc` (see 4.4). When the unfolded body is an `\elim`, `\peval`
needs the eliminated argument to be a variable, per **arend-quirks**.

**Proof arguments under a record-valued `\func`.** Proof irrelevance does not shortcut a comparison
of `(f a pr).field x` with `(f a pr').field x` when `f` is a `\func` returning a `\new` record (a map
of spectra or a structured map built from a proof `pr`). The field call reduces first, and the bodies
are compared structurally, which is far more expensive at concrete indices. In one case the bare
proofs compared in 15ms, while the same comparison under a map's field call took 3.6s at a variable
index and minutes at a concrete one. Wrap `f` in an `\sfunc` at the use site. Its field calls are
then stuck, and the proof arguments are compared irrelevantly. State the uniform lemma over
variables in terms of the wrapper. Convert at the two ends with `transport` along `\peval`. In that
case this cut a 7.5min instance to 0.1s.

### 4.2 Name repeated composites

If the same composite term appears on both sides of many equations, wrap it in a `\func` with its
arguments:

```arend
\func P {C : RelCW} (n : Nat) (b : Fin (C.count (suc n))) (a : Fin (C.count (suc (suc n))))
  => Bouquet.project b ->*.∘* (boundaryMap {C} (suc n) ->*.∘* Bouquet.include a)
```

`degree (P n b a) = degree (P n b a)` checked in 6ms. The inlined version took 2s. The name still
unfolds, so proofs need no change. It just gives the structural comparison something to match. Also
consider this when a `\where` block repeats the same long implicit-argument list, as in
`S {C} {D} {b} F`.

### 4.3 Give `=` and `pmap` their types

- `a = {T} b` with `T` the *declared* type stops the singleton-type inference. In a test, the type
  `degreeHom X = degreeHom X` took 2.5s with the type inferred and 7ms with `= {AddGroupHom …}`.
- `pmap {A} {B} f p`, or a typed lambda `pmap (\lam (h : AddGroupHom G H) => h x) p`, does the same
  for `pmap`.
- These help with type *inference*. They do not stop a later comparison from normalizing, so they
  are cheaper to apply but weaker than 4.1.

### 4.4 Stop proofs from unfolding at their use sites

- **Propositions go in `\lemma`.** Users never see the body, and the lemma is checked once.
- **Equalities in a non-set go in `\sfunc`.** Examples are equalities of pointed maps, of Σ-types
  containing groups, and of data records. `\lemma` rejects them: "The type of a lemma must be a
  proposition".
- **A definition whose *value* is used** (a group homomorphism, a chain map) but whose body is
  expensive can also be an `\sfunc` + `eval`. Then the downstream lemmas state their equations in
  terms of the opaque name and rewrite with `eval` only at the start and the end. For a functorial
  construction, prove its laws (identity, composition, congruence in the map, naturality,
  equivalence) once in its `\where`, each with one `eval` step, and let every other proof use only
  those laws. Then no proof outside that block ever unfolds the body.

### 4.5 Restate a slow lemma in the vocabulary of its caller

If a helper is stated with a different but convertible spelling of the terms the caller uses,
the caller pays a normalizing comparison at every use. One example is the helper saying `CellStep.of F n`
while the caller says `CellSteps.lower (towerSteps F)`. State the helper with the caller's spelling.

### 4.6 Spell out universe levels

When the definitions involved are level-polymorphic, write `.{u}` on every call in both the
statement and the proof of a slow lemma, including calls to lemmas and to the level-polymorphic
definitions inside lambdas passed to `pmap`. A helper that names a lambda (`\func row.{u} … => …`)
and is then applied as `row.{u} …` fixes the level of an otherwise inferred lambda. The test for this
cause: copy the slow equation into a scratch module twice, once without and once with explicit
levels, and compare `idp` on each side.

### 4.7 Keep recursion indices symbolic

If a definition from §3's last bullet is used at an index such as `suc (suc (suc d))`, make the
arithmetic opaque: put the index behind an `\sfunc` (`\sfunc twice (m : Nat) : Nat => m + m`, with
`\peval` lemmas relating `twice (suc m)` to `suc (suc (twice m))`), and move between equal indices with
an explicit cast defined by `\elim` on the index equality. The cast's naturality and equivalence
lemmas are one-line `| _, idp => …` proofs. At most two concrete `suc`s on a variable keep the
unfolding small.

### 4.8 Prove record equalities with a lemma, not with `exts` at the use site

`exts` on an equation between records with propositional fields (homomorphisms, for example)
elaborates the record structure at the call site, which is slow when the two sides are composites
of expensive definitions. In one case `exts p` took 2s and `equals p` 0.2s, where `equals` is a lemma
proved once by `exts` over variables:

```arend
\lemma equals {G H : AddGroup} {f g : AddGroupHom G H} (p : \Pi (x : G) -> f x = g x) : f = g
  => exts p
```

Pass the two sides as explicit implicits, `equals {_} {_} {lhs} {rhs} p`. Otherwise `f` and `g` are
inferred from partially normalized forms of the goal and the argument's type no longer matches.

## 5. What did not help

- Explicit implicit arguments on `pmap degreeHom p` (still 1.5s).
- Binding the term with `\let` first.
- Explicit universe levels, when the terms had no level arguments that differed. Check `-p`
  before suspecting levels. Where levels *are* inferred, they matter a lot (4.6).
- Explicit `.{u}` on *some* calls only, such as the new call sites and not the definitions they
  use. Mixing annotated and inferred levels made one case slower than leaving all of them inferred.
  Annotate consistently (§2a A).
- Making a composite opaque (`\sfunc` + `\peval`) when the real cause was a missing level or a
  partial upstream cache: the `\peval` step was fast, but the next junction still hung.
- Writing out the middle points of a chain, or chaining through a generic `inv e1 *> q *> e2`
  lemma, while the cause was a missing `.{u}` on a call in the same expression.
- Making a definition with an expensive body an `\sfunc` *and* proving its computation rule by
  `\peval`. That ran out of memory on a cold build. Keep such a definition a `\func` and make the
  layers above it opaque instead.
- Making the structure-producing layer (`columnAction`) opaque while leaving the inner data
  (`degreeMatrix`) transparent. The type of `=` stopped being a singleton, but `idp` still
  normalized (2.4s).

## 6. Anti-patterns

- **Turning everything into `\sfunc`.** Every opaque definition needs an eval lemma and an explicit
  rewrite wherever its body is used. Hide one layer, measured, not the whole stack.
- **Guessing from source size.** The slow step is wherever an unfolding is expensive, which
  `--show-sizes` and line counts do not show.
- **Optimizing before checking the caches** (§1). A silently ignored cache makes everything slow,
  and an un-invalidated one makes a regression look fixed.
- **Keeping the scratch module.** Delete `src/Scratch.ard` and its `.arc` before a full-library run.
