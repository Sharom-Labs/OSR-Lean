# Lambert W: first verification

The real and complex [pullback proofs][pullback] use the same quotient on
both source shapes. The Jacobian-cancelling shape needs only one moment.
The other uses successive orders with the sign of the chosen coordinate
multiplying its second term. The argument and coordinate cuts are separate;
the real domain does not require positive `x` when the written source
powers permit negative `x`. The [moment proofs][moments] establish the
zero-rate power, ordinary `1F1`, logarithmic `2F2`, and the step lowering
the order by one (raising it by one when used to reduce a residual).

Two work examples replay the actual written downvalues and independently
differentiate the resulting primitives:

| Input | Reason for choosing it | Result |
|---|---|---|
| 92607: `1/(1+ProductLog[a*x^2])` | Fixed order with the cancelled Jacobian | One `1F1` moment of order `1/2` |
| 92586: `x^(-1-n*(1+p))*(c*ProductLog[a*x^n])^p` | Symbolic parameters with an algebraically forced resonance | Orders `-1` and `0`: one step and the `2F2` base |

The tests exercise both coordinate signs, regular real and complex points,
and points on either side of the principal ProductLog cut. The checks do
not use stored answers, a Wolfram kernel, or any held-aside input. Run
`PYTHONPATH=scripts python3 -m unittest test_lambert_w_extension` with
`mpmath` installed. The shared checker separately checks the rule and Lean
statements; Loial checks the proofs.

[pullback]: ../../OSR/RubiExtension/Chapter08/Section08_09/Pullback.lean
[moments]: ../../OSR/RubiExtension/Chapter08/Section08_09/Moments.lean
