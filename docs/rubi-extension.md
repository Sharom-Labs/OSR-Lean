# Rubi extension: two affine angles, Part 1

For the six circular heads (or the six hyperbolic heads), the product of
integer powers at `a+b x` and `c+d x` has an elementary local primitive
when `d=b` or `d=−b`. The four [Lean coverage theorems][coverage] include
zero slopes and every neighborhood where the original heads and powers are
defined, over ℝ and ℂ. Normalization never extends the source over a pole.

There are three Rubi-facing reductions: combine proportional bases (A2),
split two nonproportional denominators (A3), and expand nonnegative numerator
powers about the remaining denominator (A4). A3 expands
`(A L / D + B M / D)^(r+s−1)=1` before introducing integrals: its `r+s`
terms each have at most one angular pole. The zero-determinant mixed
hyperbolic chart is needed over ℂ but is not exported as a real matching
rule. Stationarity, reciprocal normalization, reflection, and chart choice
are not separate `Int` downvalues. The terminal order is existing one-angle
rules first, with a checked recurrence and half-angle chart behind them.

The [ledger][ledger] lists placements, exact proofs, measures and witnesses.
The `.m` files are a review bundle, not part of the shipped Rubi catalogue;
`python3 scripts/check_rubi_extension.py` checks their statements against
Lean. The [verification report][report] records the derivative check,
answer sizes and release-first pattern argument. No Mathematica run or
upstream offer was made.

[coverage]: ../OSR/RubiExtension/Chapter04/Section04_07/Coverage.lean
[ledger]: ../data/rubi-extension.tsv
[report]: ../rubi-extension/two-angle-verification.md
