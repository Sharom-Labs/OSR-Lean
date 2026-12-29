# Chapter01.Section01_03_01.ProofsPolynomialCuts: 1.3.1 u (a+b x+c x^2+d x^3)^p

File: `OSR/Rubi/Chapter01/Section01_03_01/ProofsPolynomialCuts.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.3.1 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_03_01Rule010PolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule010PolynomialPowerRewriting_holds_complex`.
- Review: `EqQ[Expon[Px, x], 3]`; `NeQ[Coeff[Px, x, 3], 0]`; `EqQ[Add[Multiply[Power[Coeff[Px, x, 1], 2], Power[Coeff[Px, x, 2], 2]], Multiply[-1, 4, Coeff[Px, x, 0], Power[Coeff[Px, x, 2], 3]], Multiply[-1, 4, Power[Coeff[Px, x, 1], 3], Coeff[Px, x, 3]], Multiply[18, Coeff[Px, x, 0], Coeff[Px, x, 1], Coeff[Px, x, 2], Coeff[Px, x, 3]], Multiply[-1, 27, Power[Coeff[Px, x, 0], 2], Power[Coeff[Px, x, 3], 2]]], 0]`; `NeQ[Add[Power[Coeff[Px, x, 2], 2], Multiply[-1, 3, Coeff[Px, x, 1], Coeff[Px, x, 3]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #20, `OSR.Rubi.rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.59).

```
pattern:    Int[Power[Px_, p_], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Px, x, 3], Not[IntegerQ[p]]}
result:     With[{Set[a, Coeff[Px, x, 0]], Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]]}, Condition[Star[Multiply[Power[Px, p], Power[Multiply[Power[Add[Power[c, 3], Multiply[-1, 4, b, c, d], Multiply[9, a, Power[d, 2]], Multiply[d, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], p], Power[Add[Multiply[b, c], Multiply[-1, 9, a, d], Multiply[2, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], Multiply[2, p]]], -1]], Int[Multiply[Power[Add[Power[c, 3], Multiply[-1, 4, b, c, d], Multiply[9, a, Power[d, 2]], Multiply[d, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], p], Power[Add[Multiply[b, c], Multiply[-1, 9, a, d], Multiply[2, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], Multiply[2, p]]], x]], And[EqQ[Add[Multiply[Power[b, 2], Power[c, 2]], Multiply[-1, 4, a, Power[c, 3]], Multiply[-1, 4, Power[b, 3], d], Multiply[18, a, b, c, d], Multiply[-1, 27, Power[a, 2], Power[d, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, 3, b, d]], 0]]]]
```

### 1.3.1 #7 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_03_01Rule007PolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule007PolynomialPowerRewriting_holds_complex`.
- Review: `EqQ[Expon[Px, x], 3]`; `NeQ[Coeff[Px, x, 3], 0]`; `EqQ[Add[Multiply[Coeff[Px, x, 1], Coeff[Px, x, 2]], Multiply[-1, Coeff[Px, x, 0], Coeff[Px, x, 3]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.54).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Px_, p_], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Px, x, 3], Not[IntegerQ[p]]}
result:     With[{Set[a, Coeff[Px, x, 0]], Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]]}, Condition[Star[Multiply[Power[Px, p], Power[Multiply[Power[Add[c, Multiply[d, x]], p], Power[Add[b, Multiply[d, Power[x, 2]]], p]], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], p], Power[Add[b, Multiply[d, Power[x, 2]]], p]], x]], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]]]
```

### 1.3.1 #1 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_03_01Rule001FunctionTimesPolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule001FunctionTimesPolynomialPowerRewriting_holds_complex`.
- Review: `EqQ[Expon[Px, x], 3]`; `NeQ[Coeff[Px, x, 3], 0]`; `EqQ[Coeff[Px, x, 0], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #46, `OSR.Rubi.rubi05_03_06Rule046ExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.53).

```
pattern:    Int[Multiply[u., Power[Px_, p_]], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Px, x, 3], EqQ[Coeff[Px, x, 0], 0], Not[IntegerQ[p]]}
result:     With[{Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]]}, Star[Multiply[Power[Px, FracPart[p]], Power[Multiply[Power[x, FracPart[p]], Power[Add[b, Multiply[c, x], Multiply[d, Power[x, 2]]], FracPart[p]]], -1]], Int[Multiply[u, Power[x, p], Power[Add[b, Multiply[c, x], Multiply[d, Power[x, 2]]], p]], x]]]
```
