# Chapter01.Section01_01_02_08.ProofsSquareRootSubstitution: 1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_08/ProofsSquareRootSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.2.8 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real`.
- Review: `Not[IntegerQ[n]]`; `IntegerQ[m]`; `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.1.2.8 #119, `OSR.Rubi.rubi01_01_02_08Rule119OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.76).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], ILtQ[m, 0], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[e, m], Power[Power[d, Add[m, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, n], 1]], Power[Add[Multiply[-1, c], Power[x, 2]], m], Power[Add[Multiply[b, Power[c, 2]], Multiply[a, Power[d, 2]], Multiply[-1, 2, b, c, Power[x, 2]], Multiply[b, Power[x, 4]]], p]], x], x, Sqrt[Add[c, Multiply[d, x]]]]]
```

### 1.1.2.8 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_complex`.
- Review: `Not[IntegerQ[n]]`; `IntegerQ[m]`; `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.1.2.8 #119, `OSR.Rubi.rubi01_01_02_08Rule119OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.76).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], ILtQ[m, 0], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[e, m], Power[Power[d, Add[m, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, n], 1]], Power[Add[Multiply[-1, c], Power[x, 2]], m], Power[Add[Multiply[b, Power[c, 2]], Multiply[a, Power[d, 2]], Multiply[-1, 2, b, c, Power[x, 2]], Multiply[b, Power[x, 4]]], p]], x], x, Sqrt[Add[c, Multiply[d, x]]]]]
```

### 1.1.2.8 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real`.
- Review: `Not[IntegerQ[m]]`; `IntegerQ[n]`; `IntegerQ[p]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.1.2.8 #119, `OSR.Rubi.rubi01_01_02_08Rule119OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.74).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], ILtQ[n, 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[Power[e, Add[n, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Add[Multiply[e, c], Multiply[d, Power[x, 2]]], n], Power[Add[Multiply[a, Power[e, 2]], Multiply[b, Power[x, 4]]], p]], x], x, Sqrt[Multiply[e, x]]]]
```

### 1.1.2.8 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_complex`.
- Review: `Not[IntegerQ[m]]`; `IntegerQ[n]`; `IntegerQ[p]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.1.2.8 #119, `OSR.Rubi.rubi01_01_02_08Rule119OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.74).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], ILtQ[n, 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[Power[e, Add[n, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Add[Multiply[e, c], Multiply[d, Power[x, 2]]], n], Power[Add[Multiply[a, Power[e, 2]], Multiply[b, Power[x, 4]]], p]], x], x, Sqrt[Multiply[e, x]]]]
```
