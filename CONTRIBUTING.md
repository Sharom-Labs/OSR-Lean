# Contributing to OSR-Lean

OSR-Lean states the integration rules of Rubi, the rule-based integrator, as
data, and proves or refutes each one in Lean 4 with Mathlib, over ℝ and over
ℂ. Thousands of rules are stated but not yet proved. Each one is a small,
self-contained theorem, and many people can work at once without getting in
each other's way. You can prove one rule, or a few dozen.

Most contributions are written by a coding agent that a person directs. If
you use one, point it at [AGENTS.md](AGENTS.md); it is the order of work and
the fast inner loop. This file is the reference both of you can rely on.

- [Work board](https://sharom-labs.github.io/OSR-Lean/work/): every unit of
  work, its open rules, their difficulty, and who holds it.
- [Good first proofs](https://sharom-labs.github.io/OSR-Lean/work/good-first-proofs.html):
  easy rules with a close proved rule to copy from.
- [Status page](https://sharom-labs.github.io/OSR-Lean/): every rule, its
  status, and its Lean theorems. [STATUS.md](STATUS.md) has the counts.

Pull requests target `main`.

## Set up a checkout

Install [elan](https://github.com/leanprover/elan), [just](https://github.com/casey/just),
[Python 3.11 or later](https://www.python.org/), [Rust](https://rustup.rs), and
[uv](https://docs.astral.sh/uv/). Make sure `lake` is on your `PATH`.

```bash
git clone https://github.com/Sharom-Labs/OSR-Lean.git
cd OSR-Lean
export LOIAL_JOBS=2 LEAN_NUM_THREADS=2
just setup
lake build Mathlib --no-build
just work
```

`just setup` fetches the pinned Mathlib cache. If the cache check fails, rerun
`just setup` and check again; do not build Mathlib from source. `LOIAL_JOBS`
also limits the Loial builds started by the checks below.

Open `generated/work/good-first-proofs.md` and pick an unclaimed unit.
If `just work` reports zero open units, there are no ordinary proofs to pick
from that snapshot. To practice locally, choose an unheld unit from
`data/layout-v2.tsv` and try a small variant of one of its rules; this does not
reserve the unit. Check `data/claims.tsv` for the unit name (without `OSR.Rubi.`).

Build the unit's file. The first build installs the pinned Loial.
`loial.toml` sets `strict = true`: a build rejects incomplete proofs and
additional axioms. For example:

```bash
just build -j 2 OSR/Rubi/Chapter07/Section07_01_01/ProofsRules001To003OfPowerOfLinearInArcsinhByReduction.lean
```

For quick scratch checks, install the resident checker once:

```bash
git clone https://github.com/Sharom-Labs/Angreal.git ../Angreal
(cd ../Angreal && just build-checker)
export ANGREAL_CHECK="$PWD/../Angreal/checker/.lake/build/bin/angreal-check"
```

## Claim a unit

The unit of work is one **proofs module**: up to 25 consecutive rules of one
Rubi section, in one file, `OSR/Rubi/Chapter<nn>/Section<nn_nn>/ProofsRules….lean`
(a section of 25 rules or fewer has a single `Proofs.lean`, and a unit whose
proofs are slow to check is split again: `Proofs5_1`, `Proofs5_2`, …). A unit is
named without its `OSR/Rubi/` prefix: `Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004`.

For an ordinary contribution, claim a unit before opening a pull request.
For local practice, skip the claim and the pull request.

Every rule's proofs live in exactly one unit, and only the holder of a unit
edits its file, so two contributors never edit the same file.

1. Pick a unit on the [work board](https://sharom-labs.github.io/OSR-Lean/work/)
   that nobody holds. Each unit's page lists its open rules, easiest first.
2. Open a [claim issue](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=claim-unit.yml)
   whose title names the unit: `Claim Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004`. The first
   open claim for a unit wins. A maintainer confirms it on the issue, usually
   within a day, and the board shows your handle.
3. Open a draft pull request within 3 days, even if it proves one rule.
   Name the unit in its title.
4. A claim lapses after 14 days without activity on its pull request, and the
   unit is open again. Close your claim issue to give a unit back early.
5. Hold one unit until your first pull request is merged, and up to three
   after that.

You need not finish a unit: prove what you can, and say in the pull request
which rules you left open and why. Your claim ends when the pull request is
merged; claim the unit again to continue.

## The files of a section

```
OSR/Rubi/Chapter<nn>/Section<nn_nn>/StatedRules….lean  generated: the rules, as data  (never edit)
OSR/Rubi/Chapter<nn>/Section<nn_nn>/ProofsRules….lean  proofs of the unit's rules      (the holder edits)
OSR/Rubi/Chapter<nn>/Section<nn_nn>/Lemmas.lean        helpers shared by the section   (maintainers)
OSR/Rubi/Chapter<nn>/Section<nn_nn>/Lemmas/<Name>.lean new shared helpers              (anyone adds)
OSR/Rubi/Chapter<nn>/NoInstance.lean               rules without an instance, proved   (with data/no-instance.tsv)
OSR/Rubi/Chapter<nn>/NoInstance/<Section>.lean     the same, by section, where one file would be too long
data/no-common-domain.tsv                         rules whose two sides never both have a value, proved
OSR/Toolkit/<Concept>.lean                        general toolkits                    (anyone adds new ones)
OSR/Heads/<Name>.lean                             meanings of functions and helpers   (reviewed separately)
```

A unit's module imports the statement module of its rules, `StatedRules…`. A new unit starts as a module with these imports and no proofs: add
yours to it.

A section whose number Rubi 4.16.1 uses for other rules than the release has a
second directory with the suffix `Version4_16` (`Section07_03_03Version4_16`).

[`data/layout-v2.tsv`](data/layout-v2.tsv) lists, for every rule, its id,
its section, its stated module, its proofs module (the unit), its
declaration, and the theorem names that count as its proofs.

Helpers that only your proofs use stay in your `ProofsRules….lean`, as
`private` theorems. A helper that other units would use goes in a **new**
file `OSR/Rubi/Chapter<nn>/Section<nn_nn>/Lemmas/<Name>.lean` (or
`OSR/Toolkit/<Name>.lean` if it is not about one section); adding a file never
conflicts with anyone. Name the file by its subject, say in one line at its top what it is about,
and look in the [list of shared lemmas](docs/shared-lemmas.md) first. Don't import the `Stated` or
`Proofs` module of another section: `just check-mine` stops there
([where a shared lemma goes](docs/core-v2.md#where-a-shared-lemma-goes)). Never edit `Stated….lean`, `Lemmas.lean`, an existing
toolkit, `OSR/Heads/`, or the core modules: everything that imports them
rebuilds (for the core, the whole library of about 600 modules), and
other contributors' open work would conflict.

## Imports: write, run, done

Write the proof, then let a script write the import list:

```bash
just fix-imports                                  # the files that you changed
just fix-imports OSR/Rubi/Chapter07/Section07_01_01/ProofsRules001To003OfPowerOfLinearInArcsinhByReduction.lean   # or the ones you name
```

It finds out what the file uses, adds what is missing, removes what is not used, sorts the list, and
has Lean check the file with it. An import is `public` if a statement or a definition needs it, and a
plain `import` if only proofs do: then a change there rebuilds your file and nothing that imports it.

To have the whole library in view while you write, start with `just fix-imports --draft FILE`. When
the proof is done, `just fix-imports FILE` replaces that by the few imports that it uses. A name that
the library doesn't have comes back with similar ones and their files.

If the file is built and you only want unused imports gone, `just fix-imports --no-check FILE` answers
at once and leaves the check of the new header to your next build.

If Lean needs an import for a reason that the script can't see, it writes `-- shake: keep` behind it.
You can do the same, and that import stays. `just check-mine` tells you when a header needs a new run.

## Names

Every name follows [Mathlib's style](https://leanprover-community.github.io/contribute/naming.html), in full words:

- theorems and lemmas are `snake_case`, and a definition named inside one is in `lowerCamelCase` (`hasDerivAt_sin`);
- types, structures, and definitions of propositions are `PascalCase`, and so are namespaces, files, and folders;
- functions and other values are `lowerCamelCase`.

A name has to be clear alone, where someone meets it without its file: `powerDerivativeLaws_real` says what it is,
`laws` does not. Two names never differ only by a number, a prime, or a letter that nobody can explain. `just check-names`
checks the capitals, and `just check-mine` does it for the files that you change.

A rule is named by its section and number, padded so that names sort in RUBI's order, then by what it integrates,
then by what it does:

| What | Name |
|---|---|
| Rule 32 of section 4.7.4 in release 4.17.3.0 | `rubi04_07_04Rule032…`, in the namespace `OSR.Rubi`; its id is `integration.` and the same name |
| A rule that only the later rule list has, or only 4.16.1 | `rubi04_07_04UnreleasedRule…`, `rubi04_07_04Version4_16Rule…` |
| What it does, the last words | `ClosedForm`, `Reduction` (to integrals of the same kind), `Expansion` (a sum of integrals), `Rewriting`, `Substitution`, `ByParts`, `Unevaluated` |
| A variant | the whole name of its rule, and how it differs: `…ReductionNondegenerate`, `…ReductionCorrected`, `…ReductionAwayFromBranchCuts` |
| Proof, for every exponent | `<rule>_holds_real`, `<rule>_holds_complex`: `<rule>.HoldsForAllExponents .real`, or `<rule>.HoldsForAllExponentsWithHeads <rule>.heads .real` for a rule with open heads |
| Proof, only for integer exponents | `<rule>_holds_real_integer_exponents`: `<rule>.Holds .real`, or `<rule>.HoldsForIntegerExponentsWithHeads <rule>.heads .real` |
| Counterexample | the same with `_not_holds_`: `<rule>_not_holds_real_integer_exponents` |

| Good | Bad | Why |
|---|---|---|
| `rubi01_01_01_02Rule005TwoLinearPowersRewriting` | `rule5` | says which rule, and what about |
| `rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_real` | `r1112c5_holdsF_real` | the claim in words, not in letters |
| `hasDerivAt_log_abs` | `HasDerivAt_logAbs` | a theorem is `snake_case`, and `HasDerivAt` starts small in it |
| `ReductionHoldsForAllExponents` | `antiderivRecHoldsF` | a proposition is `PascalCase`, in full words |
| `ProofsRules001To003OfPowerOfLinearInArcsinhByReduction.lean` | `Proofs7.lean` | says what is inside |

The theorem names are the contract: the exporter finds a proof by its name, checks that its type is exactly the
statement in the table, and checks that it is declared in the rule's unit. A proof or a counterexample needs no entry
anywhere; only a new variant does (step 4 of the [worked example](#worked-example-rubi-711-ab-arcsinhc-xn)). A theorem
with a misspelled name is not found, and the rule stays unproved. `just scratch RULE` writes the right name and
statement for you. `data/names/` has every old name with its new one.

## Which statement to prove

For open heads, write `rubiX.HoldsForAllExponentsWithHeads rubiX.heads .real`
without parentheses around `rubiX.heads`.

Over ℂ the interpretations use principal values, not freely chosen branches.
Use the domain of the expressions as written. Check branch cuts before using
identities that split powers or roots or add logarithms. A needed parameter
restriction belongs in `conditions`, never in a modified integrand.

| The rule | Prove |
|---|---|
| uses only the original symbols, and its exponents are integers (constants, or forced by conditions such as `IGtQ[m, 0]`) | `Holds` |
| has a symbolic or fractional exponent, such as `(a+b x)^m` with `m` free | `HoldsForAllExponents` (`fractional_powers/1`): a `Holds` proof says nothing about `m = 1/2` and counts as "proved for integer exponents only" |
| uses an open head (a polynomial `Px`, `PolynomialQuotient`, `F[…]` of `x`, the imaginary unit, …) | `HoldsForIntegerExponentsWithHeads` (or `HoldsForAllExponentsWithHeads` for symbolic exponents) |

The work list says which for each rule. A `HoldsForIntegerExponentsWithHeads` proof starts with
`intro E hE` and `osr_heads`, which turns each head into its meaning
(`OSR/Heads/<Name>.lean`), and then goes on like a `Holds` proof.

## Worked example: Rubi 7.1.1, (a+b arcsinh(c x))^n

Section 7.1.1 has three rules, so its unit is the whole section,
`Chapter07.Section07_01_01.ProofsRules001To003OfPowerOfLinearInArcsinhByReduction` (file `OSR/Rubi/Chapter07/Section07_01_01/ProofsRules001To003OfPowerOfLinearInArcsinhByReduction.lean`).

**The rule.** Rule 1 reads `∫(a + b arcsinh(c x))^n dx = x (a + b
arcsinh(c x))^n − b c n ∫x (a + b arcsinh(c x))^(n−1)/√(1 + c² x²) dx` when
`n > 0`. The unit’s `StatedRules…` import declares it as `OSR.Rubi.rubi07_01_01Rule001PowerOfLinearInArcsinhReduction`: its integrand,
result, the residual integral `I1`, and the condition, transcribed from Rubi
without simplification. Read it, but don't edit it.

**1. Scratch file.**

```bash
just scratch integration.rubi07_01_01Rule001PowerOfLinearInArcsinhReduction real     # writes .scratch/rubi07_01_01Rule001PowerOfLinearInArcsinhReduction_holds_real_integer_exponents.lean
just check-file .scratch/rubi07_01_01Rule001PowerOfLinearInArcsinhReduction_holds_real_integer_exponents.lean --resident
```

The first check fails and prints the goal. `rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.Holds .real` unfolds to
`ReductionHolds`: where the integrand is defined near `t` and the
conditions hold, the residual integrand and the result are defined near `t`,
and the result's derivative is the integrand, for every antiderivative `Φ`
of the residual integrand.

**2. Prove it.** Copy the shape of the closest proved rule that the work list
names, then iterate on the scratch file:

```lean
theorem rubi07_01_01Rule001PowerOfLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.conditions rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.body rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.result rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.integrals
  intro env hc t hF
  -- n is an integer kn: v1 reads powers at integer exponents only
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_01_01Rule001PowerOfLinearInArcsinhReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_01Rule001PowerOfLinearInArcsinhReduction])
    …
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · … -- the residual integrand is defined near t
  · … -- the result is defined near t
  · … -- the derivative: product rule, chain rule through Real.arsinh, then field_simp; ring
```

Here `n` is symbolic, so this proof covers integer `n` only. The full
proof is `rubi07_01_01Rule001PowerOfLinearInArcsinhReduction_holds_real : rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.HoldsForAllExponents .real`, with the same
structure and the power lemmas of `OSR/FractionalPower/Toolkit.lean`.

**3. A counterexample.** Rule 2 divides by `b c (n + 1)`, and its conditions
allow `b = 0`. It is false as transcribed. Keep it, and refute it:

```lean
/-- counterexample: at a = 1, n = -3 and the other metavariables 0 the
conditions hold and the integrand is defined everywhere, but the result is not
defined at x = 1. -/
theorem rubi07_01_01Rule002PowerOfLinearInArcsinhReduction_not_holds_real_integer_exponents : ¬ rubi07_01_01Rule002PowerOfLinearInArcsinhReduction.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_01_01Rule002PowerOfLinearInArcsinhReduction.conditions rubi07_01_01Rule002PowerOfLinearInArcsinhReduction.body rubi07_01_01Rule002PowerOfLinearInArcsinhReduction.result rubi07_01_01Rule002PowerOfLinearInArcsinhReduction.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" then -3 else if s = "a" then 1 else 0) (1 : ℝ) …
```

The docstring is the finding that the status page shows, and it is required.
It names the witness and what goes wrong. `OSR/Calculus.lean` has the
whole family: `not_antiderivativeHoldsUnderConditions_of_result_not_defined`, `not_reductionHolds_of_result_undefined`,
`not_reductionHolds_of_residual_integrand_undefined`, and the `Subst` forms.

**4. A strengthened variant.** Three additions:

- In the unit, declare `rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyNondegenerate`: a copy of `rubi07_01_01Rule002PowerOfLinearInArcsinhReduction` with the
  missing condition `b c (n + 1) ≠ 0` appended, the id
  `integration.rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyNondegenerate`, and the same `legacyId`.
- In [`data/layout-v2.tsv`](data/layout-v2.tsv), below the parent's row, add a
  copy of that row with the new id, declaration, and theorem names.
  If the unit is long, put the variant into a new file `Proofs<Topic>.lean` in the same folder instead,
  and name that file's module in the row, for the statement and for the proofs.
- In [`data/rule-notes.tsv`](data/rule-notes.tsv), next to another rule of the
  section, add a line: the id, a tab, and a note that says what was added and
  names the parent, which stays refuted. For example: `strengthened: the
  condition b*c*(n + 1) ≠ 0 is appended. It excludes the degenerate case of the
  counterexample to integration.rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopy, which stays refuted.`

Add lines only. Never reorder `data/rule-notes.tsv` by hand. `=123` refers to
an explicit shared-text key defined earlier in that file, not to line 123.
Write a new variant's note in full; don't allocate a shared key. Copy every
theorem name in the parent's layout row with the variant suffix added to the
rule declaration within each name, even if you prove only one of them. Then prove `rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents` like any rule. A corrected
variant (`…Corrected`, note starting `corrected:`) changes the result instead.

**5. Paste and check once.** Move the finished theorem into the unit, then
run the commands under [Definition of done](#definition-of-done).

## Soundness rules

A proof of the wrong statement is worse than no proof. These are hard rules:

- No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`,
  `extern`, `unsafe`, `macro`, `elab`, or `#eval`. Every theorem depends only on
  `propext`, `Classical.choice`, and `Quot.sound`. The resident checker and the
  export audit enforce it.
- Leave the parent statement and its `legacyId` unchanged. A strengthened
  variant keeps the exact integrand and result and adds conditions; a
  corrected variant changes the result. Never put a restriction in the
  integrand. A change to the parent or its transcription needs separate review.
- `data/condition-ranges.tsv` records what the formula needs beyond Rubi's
  selection tests. In its `test` column, `+` introduces an extra condition;
  `written` preserves a strengthened variant's hand-written Lean conditions
  when they refer to the source expression itself. For `written`, give the
  condition and reason and keep the variant's `strengthened:` note. This table
  is maintained separately from a claimed proof; do not include edits to it in
  a normal claim-scoped change. See [data/README.md](data/README.md).
- No vacuous proofs. A proof that works because the hypotheses can never hold
  proves nothing. Examples are a variant whose added condition contradicts the
  others, or a v1 proof of a rule whose conditions no integer exponent meets
  (prove it under `HoldsForAllExponents` instead). Reviewers check every variant's
  conditions for satisfiability. If your proof never uses the integrand's
  definedness or the derivative, look again.
- Don't state rules by hand. A rule the generator cannot state needs a head
  (`OSR/Heads/`) or a generator change, which is reviewed separately: say so on
  an issue.
- Don't raise `maxHeartbeats` above 400000, and don't set `maxRecDepth`. A
  proof that needs more is too slow for everyone who builds the library;
  split it instead.

## Definition of done

Run these from the checkout root, with the unit path in `FILE`:

```bash
just fix-imports "$FILE"
just check-file "$FILE" --resident
just check-mine origin/main
just verify-changed origin/main
```

Use the remote-tracking ref for the main branch you started from; `origin/main`
is the one in a fresh clone. `verify-changed` scans for incomplete proofs,
builds, exports, validates, and runs `scripts/check_instances.py`. Check that
`generated/integration.osr.json` or `generated/integration.fractional_powers.json`
names your theorem. If not, compare its name, type, and file with the layout row.

If the instance search misses your rule, check its conditions first. A real
witness must satisfy the conditions at parameters and a point where the
integrand is defined and nonzero. See [settled instances](data/README.md#settled-instances)
for a witness the search cannot find. The search is not a proof.

For a pull request, commit the proof and run `just scope YOUR_HANDLE origin/main`.
It needs a real claim; skip it for local practice. Report the before and after
status per domain, each new theorem's `#print axioms`, the commands run, and
any rules you tried but left open. No `sorry` in a hand-in. Do not add attribution
lines to commits.

## What reviewers check

The Lean kernel checks the proofs. Reviewers check what the kernel cannot:

- **Scope:** only the claimed units' files changed; no build files, scripts,
  core, heads, or generated files.
- **Statements:** no existing rule changed; each variant keeps the parent's
  `legacyId`, appends conditions (strengthened) or changes the result
  (corrected), and has satisfiable conditions and an honest finding.
- **Counterexamples:** the docstring names the witness, and if the rule has
  a `heuristic:` or `syntactic:` finding, says whether the witness also passes
  Rubi's test.
- **Cost:** no proof that takes more than a few seconds to elaborate where a
  faster one is easy, and no imports of aggregate modules (`OSR.Integration`,
  `OSR.Generated.All`).
- **The audit:** the export finds every new theorem by name, in its home
  unit, with the expected type and only the standard axioms.

A pull request written before core v2 (section modules
`OSR/Rubi/Section<…>.lean`) can still be merged; a maintainer ports it.

Maintainers verify on their own machine. Small pull requests are verified
together in batches, and you will see the result on your pull request,
usually within a day.

## Questions and problems

- Questions: open a [question](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=question.yml).
- A rule looks wrong (transcription, finding, status, or interpretation): open a
  [rule problem](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=rule-problem.yml).
- Background: [docs/integration.md](docs/integration.md) (the statement
  forms), [docs/fork-changes.md](docs/fork-changes.md) (findings and the
  non-integer power extension), and [docs/trust-model.md](docs/trust-model.md)
  (what a proof here means).

## License

OSR-Lean is MIT-licensed ([LICENSE.md](LICENSE.md)). By contributing, you
agree that your contribution is licensed the same way.
