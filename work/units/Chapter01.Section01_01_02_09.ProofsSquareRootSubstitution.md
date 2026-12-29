# Chapter01.Section01_01_02_09.ProofsSquareRootSubstitution: 1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_09/ProofsSquareRootSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.2.9 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution_holds_real`.
- Review: `Not[IntegerQ[m]]`; `IntegerQ[n]`; `IntegerQ[p]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.1.2.9 #99, `OSR.Rubi.rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsSubstitutions` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], IGtQ[p, 0], ILtQ[n, 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[Power[e, Add[n, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Add[Multiply[e, f], Multiply[-1, d, g], Multiply[g, Power[x, 2]]], n], Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]], Multiply[-1, 2, c, d, Power[x, 2]], Multiply[c, Power[x, 4]]], p]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```

### 1.1.2.9 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution_holds_complex`.
- Review: `Not[IntegerQ[m]]`; `IntegerQ[n]`; `IntegerQ[p]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.1.2.9 #99, `OSR.Rubi.rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsSubstitutions` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], IGtQ[p, 0], ILtQ[n, 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[Power[e, Add[n, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Add[Multiply[e, f], Multiply[-1, d, g], Multiply[g, Power[x, 2]]], n], Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]], Multiply[-1, 2, c, d, Power[x, 2]], Multiply[c, Power[x, 4]]], p]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```
