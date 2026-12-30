# Rubi extension: two affine angles

These are new rules for gaps in Rubi, not rules from any Rubi release.
`data/rubi-extension.tsv` records the proposed placement, proof, termination
measure and examples for each rule. The `.m` files use Rubi's pattern syntax;
`python3 scripts/check_rubi_extension.py` checks that their core-v2 translation
agrees with the Lean declarations. Those declarations carry extension provenance
and no release ID. They are not counted in Rubi release statistics.

The first rules treat two sine factors with the same affine slope. If their
phase difference has zero sine, the bases are proportional and a single
angular power remains (A2). Otherwise two negative integer orders can be split
without building a reduction tree (A3). For orders `−r, −s`, expand
`(A L / D + B M / D)^(r+s−1) = 1` before introducing integrals, with
`D = sin(a−c)`, `A = sin(a+b x)`, `B = sin(c+b x)`,
`L = cos(c+b x)` and `M = −cos(a+b x)`. This gives `r+s` terms: if the
first sine exponent is negative the second is nonnegative, and conversely.
The split does not divide by either cosine, even when one is zero.

The Lean proofs apply over ℝ and ℂ at every neighborhood on which the
original integrand is defined, with no branch-cut exclusion for integer
powers. They do not extend the source across canceled poles. The rules go
after existing specialized patterns; no upstream changes have been offered.
For matching examples and selector witnesses see
[`rubi-extension/sine-denominators.md`](../rubi-extension/sine-denominators.md).
