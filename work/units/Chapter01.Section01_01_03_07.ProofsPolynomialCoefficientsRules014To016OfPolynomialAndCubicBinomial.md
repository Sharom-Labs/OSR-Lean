# Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules014To016OfPolynomialAndCubicBinomial: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsPolynomialCoefficientsRules014To016OfPolynomialAndCubicBinomial.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.7 #14 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `NeQ[Coeff[P2, x, 2], 0]`; `EqQ[Add[Power[Coeff[P2, x, 1], 2], Multiply[-1, Coeff[P2, x, 0], Coeff[P2, x, 2]]], 0]`; `EqQ[Add[Multiply[b, Power[Coeff[P2, x, 1], 3]], Multiply[a, Power[Coeff[P2, x, 2], 3]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #44, `OSR.Rubi.rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.47).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[Star[Multiply[-1, Power[C, 2], Power[b, -1]], Int[Multiply[1, Power[Add[B, Multiply[-1, C, x]], -1]], x]], And[EqQ[Add[Power[B, 2], Multiply[-1, A, C]], 0], EqQ[Add[Multiply[b, Power[B, 3]], Multiply[a, Power[C, 3]]], 0]]]]
```

### 1.1.3.7 #14 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `NeQ[Coeff[P2, x, 2], 0]`; `EqQ[Add[Power[Coeff[P2, x, 1], 2], Multiply[-1, Coeff[P2, x, 0], Coeff[P2, x, 2]]], 0]`; `EqQ[Add[Multiply[b, Power[Coeff[P2, x, 1], 3]], Multiply[a, Power[Coeff[P2, x, 2], 3]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #44, `OSR.Rubi.rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.47).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[Star[Multiply[-1, Power[C, 2], Power[b, -1]], Int[Multiply[1, Power[Add[B, Multiply[-1, C, x]], -1]], x]], And[EqQ[Add[Power[B, 2], Multiply[-1, A, C]], 0], EqQ[Add[Multiply[b, Power[B, 3]], Multiply[a, Power[C, 3]]], 0]]]]
```
