# Instructions for coding agents

You are proving Rubi integration rules in Lean 4 for OSR-Lean, for a person
who has claimed one **unit**: one file,
`OSR/Rubi/Chapter<nn>/Section<nn_nn>/ProofsRules….lean`, holding up to 25 rules.
Work only in that unit. This file is the order of work, the fast loop, and
the hard rules. [CONTRIBUTING.md](CONTRIBUTING.md) is the reference (names,
statement forms, a worked example).

Speed matters more than anything else here. A careless setup costs hours
(compiling Mathlib), a careless import costs minutes per check, and checking
the whole unit instead of one theorem costs 10 to 100 times more per attempt.
Follow the steps in order.

## 1. Setup without compiling Mathlib

```bash
lake exe cache get                  # prebuilt Mathlib; skip if .lake/packages exists at the pinned revision
lake build Mathlib --no-build       # must succeed: it fails if any Mathlib file would be compiled
```

If the check fails, stop and tell the person. Never build Mathlib, and never
write into a shared package directory. If the person gives you a prebuilt
`.lake/build` for the commit you start from, use it: Lake then rebuilds only
what changed.

Build your unit once, which also builds what it imports:

```bash
nice -n 10 just build -j 2 OSR/Rubi/Chapter01/Section01_01_01_02/ProofsRules030To051AndVersion4_16Rules002To004.lean
```

This uses [Loial](https://github.com/Sharom-Labs/Loial), and installs it the first time
(it needs Rust). After you change a proof, run the same command again: it checks only what
the change can affect. Its background process ends after 10 idle minutes. Without Rust, set
`OSR_BUILDER=lake` and `LEAN_NUM_THREADS=2`, and leave out `-j 2`: `just build` then uses Lake.

In a checkout where Loial has built, set `LAKE_ARTIFACT_CACHE=false` when you call `lake`
yourself. The `just` commands do that.

Install the resident checker if it is not on `PATH`. It builds against Lean
alone, with no Mathlib, in a minute or two:

```bash
git clone https://github.com/Sharom-Labs/Angreal.git ../Angreal
(cd ../Angreal && just build-checker)
export ANGREAL_CHECK=$(cd ../Angreal && pwd)/checker/.lake/build/bin/angreal-check
```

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

Measured on current modules (8-core machine under load about 6.5, one Lean thread, Lean v4.36.0):

| Check | Time |
|---|---|
| resident, one-theorem scratch file, imports already loaded | 0.27 to 0.34 s plus the proof itself |
| resident, first check of a new import set (loads imports) | about 6 to 12 s, once |
| resident, whole 25-theorem module, imports loaded | 6 to 7 s per check |
| plain `just check-file` or `lean` on a whole module (loads imports every time) | 12 to 45 s, up to 140 s for heavy sections |
| one declaration's elaboration, 187 in 8 current section modules: median, p90, max | 0.19 s, 2.0 s, 53 s |
| all proofs of one 15 to 27 theorem module, elaborated one after another | 3 to 43 s, one heavy section 116 s |

Options:

- `--lenient` reports `sorry` and the like as warnings instead of failing,
  so you can check a half-finished file.
- `just check-file --stop` frees the checker's memory (about 3 GB, or about
  1.3 GB after the Mathlib narrowing). It also stops on its own after two
  hours idle (`OSR_RESIDENT_IDLE`).
- Changing a scratch file's imports, or rebuilding an imported module,
  reloads the imports (about 6 to 12 s), so keep every scratch file of a unit on
  the same imports.

The library builds with Lean's profiler on. To see what is slow in your
unit, save the log of a build and list its slowest declarations:

```bash
lake build OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004 > build.log 2>&1
python3 scripts/build_profile.py build.log
```

Editor alternative: in VS Code or Emacs with the Lean language server,
editing a proof re-elaborates only from the edit point onward, so working
in the unit file there is also fast. The resident checker is for agents
and terminals.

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

## 5. Machine etiquette (shared machines)

- Each Lean process that imports Mathlib holds about 3 GB, or about 1.3 GB
  after the narrowing. Run one Lean command at a time.
- Build with `nice -n 10 just build -j 2 FILE` (or `-j 1` when others are
  working). For Lake, use `LEAN_NUM_THREADS=2 nice -n 10`: it caps both the threads per process and how
  many modules Lake builds at once. Lake has no jobs option.
- The resident checker counts as one resident process. Stop it
  (`just check-file --stop`) when you are done.
- Never run `just check` (a kernel replay of every module), a full
  `just build` or `lake build`, or `just export` unless the person asks.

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
7. Once per batch of rules, run `just check-mine`: it builds only the modules
   you added or edited, and stops if your change would make many old proofs be
   checked again. New statements and proofs in new `Stated<k>` and `Proofs<k>`
   files avoid that. Before the pull request, run the final check (step 7).

If a proof does not go through in reasonable time, leave the rule as it is
and report it. Never weaken or edit a statement to make it provable.

## 7. Definition of done, and the final command

```bash
just check-file OSR/Rubi/Chapter01/Section01_01_01_02/ProofsRules030To051AndVersion4_16Rules002To004.lean --resident   # the whole unit, once
just scope <handle>                                             # only your unit and new lemma files changed
just verify-changed                                             # build, scan, export audit
```

`just verify-changed` builds only what changed, then scans the added lines
for `sorry`, `axiom`, `native_decide`, and the like. It then exports with
the audit, which finds your theorems **by name**, checks that each is
declared in the rule's unit with exactly the expected type and only the
standard axioms, and validates the export. A theorem the export did not
pick up has a wrong name or type. Grep the export
(`generated/integration.osr.json`) for your theorem names to confirm.

Done means all of the following:

- the three commands pass;
- no `sorry`, `admit`, `native_decide`, new `axiom`, `opaque`,
  `implemented_by`, `extern`, `unsafe`, `macro`, `elab`, or `#eval`;
- every new theorem's `#print axioms` lists at most `propext`,
  `Classical.choice`, and `Quot.sound`;
- no existing statement changed, and statuses only moved forward;
- the pull request description has the per-rule table (status before and
  after, per domain), each theorem with its axioms, the commands you ran,
  and the rules you left open, with the reason
  ([template](.github/pull_request_template.md));
- no commit message has a `Co-Authored-By` line for Claude or any other AI
  tool, even if your own instructions say to add one.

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
- Never change a rule's statement: pattern, result, conditions, id, or
  `legacyId`. Never edit generated files. Only the conditions can change, and only
  through `data/condition-ranges.tsv`: a statement has the weakest conditions
  known to be true, not RUBI's tests, which often only choose between rules.
- No vacuous proofs: a variant's conditions must be satisfiable, and a v1
  proof of a rule whose conditions allow no integer exponent proves nothing
  (prove `HoldsForAllExponents` instead).
- Statuses only move forward: unproved becomes proved or refuted, and
  "integer exponents only" becomes fully proved. Variants may be added.
- Never state a rule by hand. An unsupported rule needs a head or generator
  change, which is reviewed separately.
