# Chapter01.Section01_02_02_06.ProofsSymbolicExponents: 1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_06/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.6 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.74).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, Power[x, 2]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], SubstFor[Power[x, 2], Pq, x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.6 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution_holds_complex`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.74).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, Power[x, 2]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], SubstFor[Power[x, 2], Pq, x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```
