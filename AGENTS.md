# Instructions for coding agents

You are proving Rubi integration rules in Lean 4 for OSR-Lean, for a person
who has claimed one **unit**: the proof file named in `data/layout-v2.tsv`.
Work only in that unit. This file is the order of work, the fast loop, and
the hard rules. [CONTRIBUTING.md](CONTRIBUTING.md) is the reference (names,
statement forms, a worked example).

Speed matters more than anything else here. A careless setup costs hours
(compiling Mathlib), a careless import costs minutes per check, and checking
the whole unit instead of one theorem costs 10 to 100 times more per attempt.
Follow the steps in order.

## 1. Set up the checkout

Follow [Set up a checkout](CONTRIBUTING.md#set-up-a-checkout). Keep
`LOIAL_JOBS=2` for checks that build indirectly, and use `just build -j 2 FILE`
for direct builds. Do not turn off Loial's `strict = true`.

## 2. Find the work

- `generated/work/units/<unit>.md`, from `just work`, or the [work
  board](https://sharom-labs.github.io/OSR-Lean/work/). It lists each open
  rule, easiest first, with its statement, what to prove (`Holds`, `HoldsForAllExponents`,
  or `HoldsForIntegerExponentsWithHeads`), and the closest proved rule with that rule's theorem and
  module.
- `data/layout-v2.tsv`: rule id → unit file, rule declaration, and the
  theorem names the exporter will look for. Use these names exactly: a
  misspelled name is not found, and the rule stays unproved.

Before writing a proof, open the closest proved rule's theorem and copy its
structure. Most rules in a section share one proof shape.

## 3. The inner loop: one theorem in a scratch file

The resident checker keeps the imports loaded, but it re-elaborates the
**whole file** you give it. Never iterate inside `Proofs<k>.lean`.

```bash
just scratch integration.rubi01_01_01_02Rule006TwoLinearPowersReduction real fractional   # writes .scratch/<rule>_holds_real.lean
just check-file .scratch/<rule>_holds_real.lean --resident
```

The scratch file has the unit's imports, the namespace, and the theorem with
its exact name and statement, and its body is `done`. The first check
therefore fails and prints the goal. Edit the proof and re-run. `.scratch/`
is ignored by git.

Changing imports reloads them. Use the scratch file until the proof is finished.
`just check-file --stop` releases the resident checker when done.

## 4. What not to touch

These files are imported by many modules, so a change to them rebuilds all
of them, and they are shared, so a change conflicts with other
contributors' open work:

| File | Why not |
|---|---|
| `OSR/Rubi/Chapter*/Section*/Stated*.lean` | generated rule data; every proofs module of the section imports it; editing a statement is forbidden anyway |
| `OSR/Rubi/Chapter*/Section*/Lemmas.lean` | every proofs module of the section imports it, and other units' holders work against it |
| core: `OSR/Core/`, `OSR/Expr.lean`, `OSR/FieldInterpretation.lean`, `OSR/Rule.lean`, `OSR/Calculus.lean`, `OSR/Registry.lean`, `OSR/Semantics.lean`, … | the whole library (about 600 modules) rebuilds: hours |
| `OSR/Heads/*.lean`, existing `OSR/Toolkit/*.lean` | every rule using that head or toolkit rebuilds; head meanings are reviewed separately |
| `STATUS.md`, `site/`, `data/`, `generated/`, `justfile`, `scripts/`, `lakefile.toml`, `OSR.lean` | generated or maintainer-owned; the one exception is the row and the note of a [new variant](CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) (step 4 there) |
| another unit's `Proofs<k>.lean` | someone else holds it |

Where helpers go instead:

- used only by your proofs: in your `Proofs<k>.lean`, as `private theorem`;
- useful to other units: a **new** file
  `OSR/Rubi/Chapter<nn>/Section<nn_nn>/Lemmas/<Concept>.lean`, or
  `OSR/Toolkit/<Concept>.lean` for something general. Import it from your
  unit. A new file rebuilds nothing else and conflicts with nobody.
  Look in [docs/shared-lemmas.md](docs/shared-lemmas.md) first, and import no
  `Stated` or `Proofs` module of another section (`just check-mine` stops at one).

Prefer many small files. Give each file one topic, such as a rule family or a
group of lemmas with its helpers, and a name that says it; divide along the
content, not at a line count. Most files should have 100 to 400 lines.
`just check-mine` stops at a new file with more than 1,000 lines, and at one
that already has more and grows (import lines don't count).

## 5. Build only what you need

While writing, build your unit or helper with `just build -j 2 FILE`, not the
whole library. Save the full audit for a finished change.

## 6. The order of work for one rule

1. Look the rule up in the work list: what to prove, and the closest proved
   rule.
2. Read the rule's declaration in the unit's statement module (`StatedRules….lean`;
   the unit imports it, and may have no proofs yet) and the closest proved
   rule's proof.
3. Run `just scratch <id> <real|complex> <v1|fractional|v2|v2fractional>`.
4. Check, edit, and check again with `--resident` until it passes.
5. If the rule looks false, try a witness. A counterexample is
   `<rule>_not_holds_real` with a docstring naming the witness
   ([CONTRIBUTING.md](CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn)).
   If it looks false only in a degenerate case, also add a strengthened
   variant: its declaration in your unit, its row in `data/layout-v2.tsv`,
   and its note in `data/rule-notes.tsv`.
6. Paste the finished theorem into the unit file. Repeat for the next rule.
   Then run `just fix-imports`: it writes the import list
   ([CONTRIBUTING.md](CONTRIBUTING.md#imports-write-run-done)).
7. Run the checks below on the finished change.

If a proof does not go through in reasonable time, leave the rule as it is
and report it. Never weaken or edit a statement to make it provable.

## Make a condition exact

Choose an unheld condition task from `just work` and work in the listed unit.
Keep the written expressions. Follow the
[condition review](CONTRIBUTING.md#make-a-condition-exact) and run the usual checks.
In §5.1.2 #4 over ℝ, prove the written residual is undefined at `c = 0`:
`arccos(0) = π/2`, where `tan` has no value. The existing real proof covers
`c ≠ 0`. Report the whole obstruction and the concrete example from the guide;
ask the maintainer to record `exact` for ℝ. Do not edit the shared range table
in a claim-scoped contribution.

## 7. Definition of done

Follow [Definition of done](CONTRIBUTING.md#definition-of-done) in order.
Check the exported theorem names, not just the build exit code. No `sorry`
or temporary Lean commands in the hand-in. Do not add attribution lines.

## 8. Slow traps and their fixes

| Trap | Symptom | Fix |
|---|---|---|
| Iterating in the unit file | every check re-elaborates 25 proofs (6 to 7 s resident, 12 to 140 s plain) | scratch file (step 3) |
| Importing an aggregate module (`OSR.Integration`, `OSR.Generated.All`) | its closure is about 1,370 modules: every first build and import load takes minutes and gigabytes | import the exact modules you need: the unit's `Stated`, `Lemmas`, and the toolkits it uses |
| `simp` with a large simp set on `eval`/`Defined` of a whole rule | one `simp` takes seconds to tens of seconds, or hits `maxHeartbeats` | `simp only [the rule, eval, Defined, FieldInterpretation.real, …]` with the exact lemmas; unfold one layer with `show` first; `simp?` once in the scratch file, then paste its `simp only` |
| `field_simp` or `ring` on a big goal with many atoms | slow, or does not close | `generalize` the opaque parts (powers, logarithms) to variables first, as existing proofs do (`generalize P.pow t n = y at *`); then `field_simp`; finish with `linear_combination` |
| `nlinarith` or `polyrith`-style searches | seconds to minutes, then failure | give the products as hints (`nlinarith [sq_nonneg (a - b), mul_pos ha hb]`), or prove the inequality as its own lemma |
| `decide` on large terms (lists of conditions, big numbers) | timeouts or deep recursion | `simp` with the specific definitions, or `norm_num`; `native_decide` is forbidden |
| `maxHeartbeats` timeout | `(deterministic) timeout` | find the slow tactic (`set_option profiler true` in the scratch file); split the proof into lemmas; never raise above 400000 |
| One generic proof needed for ℝ and ℂ | the same proof written twice | prove once over a field with the toolkit structure (`PowerDerivativeLaws`) and instantiate twice, as the proofs in `OSR/Rubi/Chapter01/Section01_01_01_01/` do |
| Rebuilding an imported module during the loop | the next resident check reloads imports (about 6 to 12 s) | finish the helpers first, build them once, then iterate on proofs |

## Hard rules

- Work only in your unit's file and in new lemma or toolkit files (and add the
  row and note of a new variant).
- No `sorry`, `admit`, `native_decide`, new `axiom`, or metaprogramming, also
  not in a branch that is never taken, such as `first | simp | sorry`. Every
  theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- Keep the parent unchanged. Put a restriction in the variant's conditions,
  never in its integrand. Complex functions use principal values; check the cuts.
- Never reorder `data/rule-notes.tsv` by hand. Write new notes in full.
- Write `rubiX.HoldsForAllExponentsWithHeads rubiX.heads .real` without
  parentheses around `rubiX.heads`.
- No vacuous proofs: a variant's conditions must be satisfiable, and a v1
  proof of a rule whose conditions allow no integer exponent proves nothing
  (prove `HoldsForAllExponents` instead).
- Statuses only move forward: unproved becomes proved or refuted, and
  "integer exponents only" becomes fully proved. Variants may be added.
- Do not state a new parent rule by hand. An unsupported parent needs a head
  or generator change, reviewed separately. Declare a new variant in its
  proofs module, as described in [Contributing](CONTRIBUTING.md).
