# Proposed Rubi extensions

These rules are not part of released Rubi. [`data/rubi-extension.tsv`](../data/rubi-extension.tsv)
is the common ledger for the proposed `.m` rules, their placement, real and
complex Lean proofs, termination, and verification. Run `python3
scripts/check_rubi_extension.py` to check the ledger and statements. See
[the record format](../rubi-extension/README.md) before adding a family.

**Two affine angles.** For equal or opposite slopes, the circular and
hyperbolic rules combine proportional bases, split two poles in a closed sum,
and expand about the remaining angle. The circular rules `...AtOnce` give the
coefficients of all partial fractions directly, with nothing left to expand. The complex different-slope rule expands
integer sine and cosine numerators into finite harmonics. A shared complex
reciprocal Gauss chart closes lone exponential secant and cosecant powers
on the released cut when the Gauss parameters are admissible.
[Part 1 verification](../rubi-extension/two-angles/two-angle-verification.md) ·
[Part 2](../rubi-extension/two-angles/harmonics.md) ·
[Final report](../rubi-extension/two-angles/report.md).

**Three binomials.** Pole-order reductions and elliptic terminals for the
three-binomial family (Rubi §§1.1.2.5–6). Family notes go in `rubi-extension/three-binomials/`.

**Logarithms.** Weighted logarithmic forms, including quadratics at shared roots
and affine Möbius-logarithm quotients. See the
[work, domain, and held-aside report](../rubi-extension/logarithms/report.md).

**Trinomials.** Factorization and elliptic reductions for quadratic trinomials
and even quartics (Rubi §§1.2.2.3–4). Family notes go in `rubi-extension/trinomials/`.


**Exponentials.** Rubi §§2.3, 4.7 and 6.7: matched exponential weights,
same-angle normalization, and two exponential orientations for Gauss and
Appell primitives. The typed check keeps the chart selectors (including
negated sign tests) separate from Lean's local power and special-function
domains. Rules share the section files `2.3.m`, `4.7.m`, and `6.7.m`; see
[the family notes](../rubi-extension/exponentials/plan.md) for precedence.

**Lambert W (ProductLog).** The monomial pullback retains the source powers
on two signed local charts. Its residuals use elementary moments where
available, or the existing `HypergeometricPFQ` head. See the
[family plan](../rubi-extension/lambert-w/plan.md) and
[verification report](../rubi-extension/lambert-w/report.md).

**Polylogarithms.** Rubi §8.8: integration by parts for the dilogarithm of a
rational function, [proposed by Ben Ruijl](https://github.com/RuleBasedIntegration/Rubi/issues/63),
and the same with an integer power of a linear weight. The theorems ask only that
the argument is differentiable and off the cut; its zeros are included with the limit
of `Log[1-u]/u`. Orders 3 and higher are left out, because by parts the remaining
dilogarithm with a rational weight does not close in general.

**Composed binomial powers.** §9.3 keeps the existing substitutions first.
The fallback charts use the inner power or its base on an integer lattice,
a signed conic coordinate for even weights at an inner square root, and
Gauss or Appell terminals on their local argument domains. The
[report](../rubi-extension/composed-powers/report.md) records the remaining
gaps, including the artificial pole of the reciprocal-square split.
