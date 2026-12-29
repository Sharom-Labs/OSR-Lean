# Chapter01.Section01_02_03_01.ProofsLocallyConstantFactor: 1.2.3.1 (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_01/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.1 #3 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.81).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, p]], -1], Int[Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, p]], x]]
```

### 1.2.3.1 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_01Rule011PowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `Or[NeQ[a, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #53, `OSR.Rubi.rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.7).

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, mn_]], Multiply[c., Power[x_, n.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[p]], PosQ[n]}
result:     Star[Multiply[Power[x, Multiply[n, FracPart[p]]], Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]], Multiply[c, Power[x, n]]], FracPart[p]], Power[Power[Add[b, Multiply[a, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[x, Multiply[n, p]], -1]], x]]
```
