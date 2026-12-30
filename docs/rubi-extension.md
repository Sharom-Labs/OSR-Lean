# Rubi extension rules

These rules fill gaps without changing the imported release rules. They have
extension IDs (`integration.rubiExtension…`) and are listed separately in
[`data/rubi-extension.tsv`](../data/rubi-extension.tsv), not in the Rubi release
counts. The ledger records each rule's placement, Lean proofs, measure, tests,
and upstream status. The Wolfram Language renderings are in
[`rubi-extension/`](../rubi-extension/); the Lean statements and proofs live in
`OSR/RubiExtension/`.

Rubi's selectors describe when a rule is tried. Each proof also records the
local domain on which the written expressions are differentiated. In
particular, an expansion of a principal logarithm or a principal power is
not an identity across a cut, and a canceled denominator does not enlarge
the original domain. Where a released rule already applies productively it
keeps precedence.

The first logarithm rules cover a single logarithm whose argument contains a
power of the same quadratic as the weight. The monomial order moves toward
zero, and the other residual has no logarithm. At first monomial order the
rule closes directly. See the [worked instance and guard examples](../rubi-extension/logarithms/first-rules.md).

The [quadratic continuation](../rubi-extension/logarithms/quadratic-rules.md)
includes the half-integral order recurrences, terminal `ArcSinh` and
`ArcTanh` forms, and rational parts and simple-pole closures. Translated theorem
statements are regenerated from the Rubi source, rather than maintained as
an independent copy of the formulas. The rule bundle is separate from the
proofs of chart coverage; a local derivative on one chart does not certify
dispatch on every regular source point. Three terminal formulas use an explicit pair
of opposite imaginary scales or root letters. Their complex proofs require no
projection; the ledger records the missing typed real interpretation.

The [Möbius logarithm quotient rules](../rubi-extension/logarithms/mobius-rules.md)
match the two terms together, preserving the written branch of the denominator
logarithm. The stationary ratio reduces to a constant times an inverse square.

The [inverse cube-root closure](../rubi-extension/logarithms/cube-root-rules.md)
uses the released rationalization, parts and rational expansion rules,
adding a real-chart alternative for the last affine-letter pole.

The [exponential logarithms](../rubi-extension/logarithms/exponential-rules.md)
keep the original principal log and send polynomially weighted residuals
to the released exponential polylogarithm rules.
