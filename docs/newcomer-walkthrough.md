# Newcomer walkthrough: one Rubi variant

## What was checked

I used two fresh temporary checkouts: the original instructions at landing
116, and the corrected route based on landing 117. The published snapshot
had **zero open proof units**. I chose an unheld unit from `data/layout-v2.tsv`
for a local variant instead:
`Chapter05.Section05_03_05.ProofsRules010To020WithPowersOfLinearInArccotOrArctanOfLinear`.
No claim, issue, or pull request was created. The trial proof is not part of
this branch.

For rule 5.3.5 #10, at zero slope the arccot factor is constant. The corrected
variant `…ArccotOfLinearSubstitutionAtConstantArgument` keeps the integrand,
puts `d = 0` in the conditions, and extracts the constant factor from the
integral over ℝ. For example, with `a = c = e = 1`, `b = d = f = 0`,
`m = p = 1`, and `x = 0`, the integrand is 1. The module, layout row, and
literal `corrected:` note are the only changes in the trial.

The scratch check, import rewrite, unit check, `check-mine`, and
`verify-changed` passed on the corrected route. The fractional-powers export
names the variant's `_holds_real` theorem with axioms `Classical.choice`,
`propext`, and `Quot.sound`. The instance audit searched 28,380 pairs, with
320 settled by hand and no missing instance. A targeted rerun found an
instance for the variant with nothing unevaluated. The layout and note
additions also pass the variant-row check for the selected unit. `just scope`
correctly refuses the unclaimed change; it is not a local-practice check.

| Milestone | Before: commands / minutes | After: commands / minutes |
|---|---:|---:|
| Scratch proof accepted | 13 / 3.26 | 10 / 2.18 |
| Whole proof file checked | 15 / 3.66 | 12 / 2.42 |
| Final audit and proof found in export | 21 / 16.70 | 15 / 15.46 |

Times sum top-level command durations, including cache setup, checker setup,
and failed attempts; they exclude reading, editing, and shell variable
assignments. The after run replayed the proof edit, not compiled artifacts.
Both runs had a warm machine and fresh checkout-local build directories; the
before clone used the published remote, the after clone a local copy of the
candidate branch. These times measure this route, not a build speedup. Loial
was limited to two jobs. Lake fetched or checked the cache and performed the
native exporter steps that Loial does not link.

## What got in the way

| Finding | Fix or reason |
|---|---|
| The introductory guide promised many open proofs; `just work` printed zero with no next step. | The guides and command explain the zero-open snapshot and the local variant route. Claim instructions remain for real submissions. |
| Setup alternatives conflicted; the checker install was separate, and the job limit did not carry through indirect builds. | One setup sequence covers prerequisites, the pinned cache, the resident checker, two jobs, and Loial's `strict = true`. |
| `check-file` sent stale imports to Lake in a Loial checkout. | It uses the chosen proof builder and names the file when it rebuilds imports. |
| A default `sharom/main` did not exist in a fresh clone; `check-mine` could choose the wrong comparison. | Use `origin/main` explicitly; missing-ref diagnostics tell the reader how to find the ref. |
| `scope` could not pass without a claim; its terse errors hid the row to fix. | Keep the rule id in the message, point to the variant instructions, and skip claim scope for local trials. |
| The old worked example referred to superseded modules and counterexamples to conditions already changed in the generated statement. | The example now follows the current rule and actual proof. |
| A scratch rerun could overwrite edits; open-head syntax was shown in the expanded form. | On an existing draft, the command tells readers how to check it instead. Scratch emits the dot form. |
| Complex principal values and the placement of restrictions were easy to miss. | The proof guides state both up front: retain the written integrand and put restrictions in the conditions. No `sorry` in a hand-in. |
| The notes and range tables used unexplained `=number`, `written`, and `+` entries. | The data guide explains them and separates routine variant rows from range maintenance. Never reorder notes by hand. |
| The instance check was absent from the newcomer loop; missing exports gave a traceback, and an unmatched `--rule` could appear to pass. | The final check names the instance step; targeted errors name the export or rule and the next command. The data guide explains `settled-instances.tsv`. |
| The script split made old internal paths stale. | The data guide maps the four new folders to their unchanged entry points; the layout notes now point at the existing reference reader. |
| An outdated `OSRExport` or native `OSRText` build could crash `export --built`. | Landing 117 checks freshness before writing. The separate fix measured a median 8.66 s for that probe. `check-mine` builds the native library its audit loads; `check_instances.py` reads the current JSON, not native code. |

## Leftovers

- Removed `scripts/rename_v2/notes.py` in its own commit. It described itself
  as a one-time converter from the old export. No recipe, test, importer, or
  branch porter called it; the current generator uses `scripts/rule_notes.py`.
  Running the old converter would overwrite the live notes from an old export.
- Kept `scripts/rename_v2/findings.py` and the rename tables. The former is
  an old-export recovery tool, not part of the contributor run. The tables
  still serve `port_branch.py` and other migration tools. The underlying
  Rubi vendor script is still named in the data provenance.
- Removed no TSV columns. The layout columns are read and round-tripped by
  `scripts/work/layout.py` and used by the exporter or scope checks. The
  range and note fields feed the generators and status inventory; the
  four settled-instance fields are read and validated by the instance check.
  `rubi_version` still distinguishes old and late rules in the work board
  and the state and status tools.
- No standalone document was certainly dead. `docs/worked-example.md` is
  linked by the README and the question template, so it was corrected rather
  than removed. `docs/core-v2.md` remains linked as layout history and guidance.
  `scripts/names/rename.py` and `scripts/work/test_work.py` are unchanged.

## Proposal: stable note keys, not row positions

The current numbers are already explicit keys, not physical line numbers.
The format is still order-dependent in the Lean and Python readers, and two
branches can allocate the same next number. A duplicate definition can then
change what another rule's note means.

Keep `rule-notes.tsv` as rule id followed by ordered literal notes or `=key`
references. Move shared texts into `rule-note-texts.tsv`, with one `key<TAB>text`
per row (`root-cut-001`, for example). Load that table first. Keep old numeric
keys until there is a reason to rename them. Give new shared texts stable
short keys; keep one-off notes literal. Never silently replace the text of
an existing key. A proposed check, for approval before enabling it, would
reject duplicate keys and unresolved references and compare the old and new
exports byte for byte on the same source.

At landing 117, the note file was 8,271,568 bytes, with 7,204 definitions
and 66,640 references. Moving definitions without renaming keys costs about
one extra header line (and saves one `=` byte per definition if keys are bare).
Replacing all numeric keys with 12-character keys adds about 624,556 bytes
before that saving and the headers: about 0.62 MB, or 7.6%. The output text
and its order stay identical.

Changes would be needed in the Lean loader in `OSRExport/Discovery.lean` and
its callers, in `scripts/rule_notes.py` and its generator callers, and in
`export_parts.py` and `source-digest.sh` so the shared texts invalidate the
right export data. Update the export fixtures and the scope guidance; normal
claimed proofs still add literal notes only. Neither the format nor a new
gate check was implemented here.
