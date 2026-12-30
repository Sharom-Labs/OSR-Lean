# Entry points for the Lean-native OSR core.

export PATH := env_var('HOME') + "/.elan/bin:" + env_var('HOME') + "/.cargo/bin:" + env_var('PATH')

# Loial builds Lake projects faster (https://github.com/Sharom-Labs/Loial).  This version is used everywhere.
loial_rev := "8e7f1e06ffd08397d641f8eab930a1aed6839606"
loial_dir := env_var_or_default('XDG_CACHE_HOME', env_var('HOME') + "/.cache") + "/loial/" + loial_rev
loial := loial_dir + "/bin/loial"

# What `just build` uses: loial or lake.
builder := env_var_or_default('OSR_BUILDER', "loial")
export OSR_BUILDER := builder
export OSR_LOIAL := loial

# Where Loial has built, Lake must not copy the files into its cache, which other checkouts share.
export LAKE_ARTIFACT_CACHE := if path_exists(justfile_directory() + "/.lake/build/loial/log.jsonl") == "true" { "false" } else { env_var_or_default('LAKE_ARTIFACT_CACHE', "true") }

# Fetch pinned dependencies and the prebuilt Mathlib cache.
setup:
	lake exe cache get

# Write the generated module lists (OSR/Generated/, OSRTest/Generated/; not
# committed) from the files on disk: every recipe that builds runs it first.
gen:
	python3 scripts/aggregate.py

# Install the pinned Loial if it isn't there yet.  It needs Rust (https://rustup.rs).
setup-loial:
	@[ -x "{{loial}}" ] || command -v cargo >/dev/null || { echo "Loial needs Rust (https://rustup.rs). To build with Lake instead, set OSR_BUILDER=lake" >&2; exit 2; }
	@[ -x "{{loial}}" ] || cargo install --quiet --locked --git https://github.com/Sharom-Labs/Loial --rev {{loial_rev}} --root "{{loial_dir}}" loial

# Compile the registry, the rules and their proofs, or only some files and what they import:
# `just build [FILES]`.  OSR_BUILDER chooses the tool: loial (default) or lake.  Options go to it,
# too: `just build -j 4 FILE`.  Lake takes files that Loial has built as they are, so for a check
# without Loial, use a checkout in which Loial has never built.
[positional-arguments]
build *args: gen
	@case "{{builder}}" in \
	  loial) "{{just_executable()}}" setup-loial && exec env -u LAKE_ARTIFACT_CACHE "{{loial}}" build "$@" ;; \
	  lake) exec lake build "$@" ;; \
	  *) echo "OSR_BUILDER is '{{builder}}', but it has to be loial or lake" >&2; exit 2 ;; \
	esac

# What the checks need: Loial, unless OSR_BUILDER is lake.
setup-builder:
	@[ "{{builder}}" = lake ] || "{{just_executable()}}" setup-loial

# Run the test library (#guard checks and examples).
test: gen setup-builder
	python3 -c 'import sys; sys.path.insert(0, "scripts"); import builder; sys.exit(builder.build_tests())'

# Build the documentation and LLM text exports under docs/build/.
doc:
	julia --project=docs -e 'using Pkg; Pkg.instantiate(); include("docs/make.jl")'

# Replay every compiled OSR module in the kernel with leanchecker.  Each replay
# loads Mathlib (about 3 GB of memory), so replays run one at a time unless
# OSR_CHECK_JOBS asks for more in parallel; any failure fails the recipe.
check: gen
	python3 scripts/aggregate.py modules | xargs -P "${OSR_CHECK_JOBS:-1}" -I{} sh -c 'lake env leanchecker {} || exit 255'

# Elaborate one file with lean directly, without Lake's replay of every trace
# (about 15 s): `just check-file OSR/Rubi/Chapter02/Section02_01/ProofsRules002To015OfLinearPower.lean`.  Builds the file's
# imports with the chosen builder if one of them is older than its source.  --resident
# keeps the imports loaded between runs and also rejects sorry, native_decide and
# new axioms (--lenient: exit like lean); `just check-file --stop` frees it.  It
# needs Angreal's angreal-check (CONTRIBUTING.md, "Checking one file").
check-file file *options: gen setup-builder
	python3 scripts/check_file.py {{file}} {{options}}

# Write a one-theorem scratch file for a rule, with its unit's imports, under
# .scratch/ (ignored): `just scratch integration.rubi01_01_01_02Rule006TwoLinearPowersReduction [real|complex]
# [v1|fractional|v2|v2fractional]`.  Check it with `just check-file .scratch/<file> --resident`.
scratch rule *args:
	python3 scripts/work/scratch.py {{rule}} {{args}}

# Write the import lists of Lean files: `just fix-imports [FILES]`, or without files those that you
# changed.  Unused imports go, missing ones come, and Lean checks the result.  `--draft FILE` puts the
# whole library in view while you write a proof; `--check` writes nothing (scripts/fix_imports.py).
fix-imports *options: gen setup-builder
	python3 scripts/fix_imports.py {{options}}

# Write the work lists (index, one page per unit, good first proofs, work.json)
# under generated/work from site/data.json and the layout, claims and range tables.
work out="generated/work":
	python3 scripts/work/work_lists.py --out {{out}}

# Check that a change touches only units its author has claimed:
# `just scope HANDLE [BASE]` on the branch to check.
scope handle base="sharom/main":
	@git rev-parse --verify --quiet "{{base}}^{commit}" >/dev/null || { echo "scope: no revision {{base}}; run git branch -r, then just scope {{handle}} origin/main (or your main ref)" >&2; exit 2; }
	git diff --name-status {{base}}...HEAD | python3 scripts/work/claims.py scope {{handle}} - --base {{base}}

# Check your change while you work and before you hand it in: builds only the modules that you
# added or edited, and stops if the change would make many old proofs be checked again.
# `just check-mine --plan` only counts them (scripts/check_mine.py).  It also stops at a new
# import of another section's rules.
[positional-arguments]
check-mine *options: setup-builder
	python3 scripts/check_mine.py "$@"

# Verify a change against `base` when it is merged: build and test (only what changed is
# rebuilt), export, and validate.  Options after the base: --out DIR, --replay
# (leanchecker replay of the modules changed since `base`, OSR_CHECK_JOBS in
# parallel), --replay-since REV (see the script).
verify-changed base="sharom/main" *options: setup-builder
	python3 scripts/verify_changed.py {{base}} {{options}}

# Audit every proof and export the interchange JSON: `just export [OUT]`, OUT
# defaulting to `generated`.  The parts of sections with nothing changed are reused
# (scripts/export_parts.py); --full writes every part again.
export *args:
	python3 scripts/export.py {{args}}

# Export with the compiled and with the interpreted text code (OSRText), and
# require byte-identical output.
determinism:
	rm -rf /tmp/osr-a /tmp/osr-b
	just export /tmp/osr-a --full
	just export /tmp/osr-b --interpreted
	diff -r /tmp/osr-a /tmp/osr-b

# Export with the stored parts and in full, and require byte-identical output.
export-check:
	just export --compare

# Change a small copy of the library step by step (a proof, a condition, a note, ...), and require after every step that
# the export with stored parts is the full export.  --whole does it with a copy of the whole library.
test-export *options:
	python3 scripts/test_export_parts.py {{options}}

# Validate the generated JSON against the interchange schema (jsonschema-rs,
# through uv: scripts/validate.py declares its dependency inline).
validate out="generated":
	uv run -q --script scripts/validate.py schemas/ruleset.schema.json {{out}}/trigonometry.osr.json {{out}}/algebra.osr.json {{out}}/logic.osr.json {{out}}/calculus.osr.json {{out}}/integration.osr.json {{out}}/integration.fractional_powers.json

# Look for an instance of every proved rule: parameters and a point where its conditions hold and its
# integrand has a value that is not 0.  Only rules that changed are searched; --full searches all.
check-instances *options:
	python3 scripts/check_instances.py {{options}}

# Write docs/shared-lemmas.md, the list of shared lemma files, from the comments at their tops.
lemma-index *options:
	python3 scripts/lemma_index.py {{options}}

# Regenerate STATUS.md and site/data.json from an export directory written by
# `just export` (scripts/status_inventory.py; `--issues DIR` adds the chapter
# tracking-issue bodies).
status export="generated" commit=`git rev-parse --short HEAD`:
	python3 scripts/status_inventory.py {{export}} --commit {{commit}}
	python3 scripts/lemma_index.py

# Mathlib's capitalization in every name (CONTRIBUTING.md, "Names").  --text: only what needs no build.
check-names *options: setup-builder
	python3 scripts/names/check.py --all {{options}}

# Everything CI runs, built with Lake.
ci:
	OSR_BUILDER=lake "{{just_executable()}}" build
	OSR_BUILDER=lake "{{just_executable()}}" test check check-names export determinism validate check-instances
