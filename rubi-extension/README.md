# Record format for proposed Rubi extensions

Start with the [overview](../docs/rubi-extension.md). Put family notes and
local corpus-check instructions in `rubi-extension/<family>/`; do not copy
Abbasi's database or its stored solutions into this repository.

- Put proposed definitions in `rubi-extension/<section>.m`. The first comment
  names the released Rubi rule file(s) that this extends and says the proposals
  are not part of released Rubi. Give each `Int[...] := ... /; ...` one marker,
  `(* integration.rubiExtension<section><RuleName> *)`. Use `x_` inside the
  pattern and `x_Symbol` as the binder; bare `x` is valid in selectors and results.
  An order with implicit value 1 is an optional blank (`n_.`), not `n_`.
- Append one row per marker to [`data/rubi-extension.tsv`](../data/rubi-extension.tsv)
  and sort by `id`, independently of Rubi's rule order. `rubi_file` is the
  repository-relative `.m` path. `placement` locates the rule among the
  **released** patterns; `gap` says what it adds; `measure` explains why it
  ends; `tests` points to family evidence. `lean_real` and `lean_complex` are
  fully qualified theorem names. At least one theorem is required. Where there is no
  theorem for a domain, leave its cell empty and append `; no real: <reason>`
  or `; no complex: <reason>` to `gap`, respectively. Use `not offered`,
  `offered <link>` or `merged` for `upstream_status`.
- For ordinary rules, use an explicit `CalculusRule` declaration (translated
  body, result, holes/substitutions and conditions) and state each theorem as
  `rule.Holds… .real` or `rule.Holds… .complex`, without extra hypotheses.
  Branch/domain restrictions belong in the rule statement, not untracked
  assumptions on its proof. A family that needs a typed translation outside
  the core fragment should add a statement reader to the common check, not a
  second ledger or a standalone translation checker. See the finite-head
  two-angle adapter for an example.

Run `python3 scripts/check_rubi_extension.py` for the written definitions and
`loial check -j 1` on the Lean proofs. The former checks statement agreement,
not proof validity or which of the entire release's downvalues would win.

For ordinary rule records, the checker selects a section's profile from
[`scripts/rubi_extension_forms.py`](../scripts/rubi_extension_forms.py) and
the registered family modules. Put family-specific statement projections,
cut expressions, and exact shared head bundles in the family module. The
common checker still enforces one row per rule, compares the translated
fields, checks the theorem domain, and rejects missing or extra semantics.
The logarithm profile delegates signature generation to its family generator;
it does not delegate acceptance of ledger rows or rule fields.

A result with a written local `ConditionalExpression` can use a
`ConditionalForm` in its family profile. Specify the lexical bindings,
value, condition and selectors, the domain-specific theorem proposition,
and the definitions used by that proposition. The checker compares the
condition separately from the value; a written cut cannot be discarded or
replaced with an untracked Lean hypothesis. Keep result-only bindings
inside the value when evaluating one could meet an excluded point.
