#!/usr/bin/env bash
# Deterministic digest of every input that determines the exported rules:
# Lean sources, the exporter, the rule layout and its notes, the not-migrated list, Lake configuration, the dependency manifest and the toolchain.
# Prints a lowercase hex SHA-256, or with --files, these files.
set -euo pipefail
cd "$(dirname "$0")/.."
files() {
  find OSR -name '*.lean' -print
  printf '%s\n' OSR.lean lakefile.toml lake-manifest.json lean-toolchain scripts/Export.lean \
    OSRExport/CalculusRuleSets.lean OSRExport/CalculusText.lean OSRExport/CatalogueAudit.lean OSRExport/Catalogues.lean OSRExport/Discovery.lean OSRExport/Integration.lean OSRExport/LogicRuleSet.lean OSRExport/Request.lean OSRExport/RuleIndex.lean OSRExport/RuleSets.lean OSRExport/SettledHeads.lean OSRExport/StandardForm.lean OSRExport/VariantCoverage.lean OSRExport/ExactConditionRange.lean OSRText/Json.lean OSRText/StandardForm.lean OSRText/Table.lean data/layout-v2.tsv data/no-instance.tsv data/no-common-domain.tsv data/not-migrated.tsv data/rule-notes.tsv data/variant-coverage-sources.tsv data/condition-ranges.tsv
}
if [ "${1:-}" = --files ]; then
  files | LC_ALL=C sort
  exit
fi
files | LC_ALL=C sort | tr '\n' '\0' | xargs -0 sha256sum | sha256sum | cut -d' ' -f1
