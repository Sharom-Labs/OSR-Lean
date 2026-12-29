# Worked example: an arcsinh integration rule

Rubi 7.1.1 rule 1 integrates `(a + b arcsinh(c x))^n` for `n > 0`. The
result uses integration by parts and contains one residual integral.
Follow [Contributing](../CONTRIBUTING.md) for the commands; use this file to
read the example alongside the code.

## Find the statement and proof

Search [`data/layout-v2.tsv`](../data/layout-v2.tsv) for
`integration.rubi07_01_01Rule001PowerOfLinearInArcsinhReduction`. The row names:

- [`StatedRules001To003.lean`](../OSR/Rubi/Chapter07/Section07_01_01/StatedRules001To003.lean),
  which defines the rule in the namespace `OSR.Rubi`;
- [`ProofsRules001To003OfPowerOfLinearInArcsinhByReduction.lean`](../OSR/Rubi/Chapter07/Section07_01_01/ProofsRules001To003OfPowerOfLinearInArcsinhByReduction.lean),
  which proves it;
- the exact theorem names, including
  `rubi07_01_01Rule001PowerOfLinearInArcsinhReduction_holds_real`.

Read the rule's `body`, `result`, `integrals`, and `conditions` fields.
The result uses `I1` for an antiderivative of the residual integrand.
The theorem works for every choice of that antiderivative, not just a
particular formula for it.

## Read the proof

The theorem over ℝ has type
`rubi07_01_01Rule001PowerOfLinearInArcsinhReduction.HoldsForAllExponents .real`.
The proof starts where the integrand is defined in a neighbourhood and the
conditions hold. It proves that the residual integrand and result are defined
near the point, then that the derivative of the result is the integrand.

There is also a theorem ending in `_holds_real_integer_exponents`. Read it
for the elementary proof shape, not as a replacement for the all-exponent
proof. Over ℂ, use principal values and the domain of the written expressions.

## Read a related variant

The same proofs file contains
`rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyNondegenerate`.
Its conditions explicitly exclude a zero `b*c*(n + 1)` denominator. The
restriction is in the conditions, not the integrand. Compare the current
conditions of both declarations: the generated parent now already requires
`b ≠ 0` and `c ≠ 0`, so this is not an example of a current refutation.

For a new variant, read [Worked example](../CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn)
for the layout row and the finding. The [final audit](../CONTRIBUTING.md#definition-of-done)
checks the theorem's name, type, home module, and axioms; a Lean build alone
cannot tell you whether the exporter found it.
