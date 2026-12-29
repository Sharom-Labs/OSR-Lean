# Chapter01.Section01_01_01_03.ProofsReductions: 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p

File: `OSR/Rubi/Chapter01/Section01_01_01_03/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.1.3 #60 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting_holds_real`.
- Review: `IntegerQ[Add[m, Multiply[-1, n]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.3 #20, `OSR.Rubi.rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n.], Power[Multiply[f., x_], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, f, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], IGtQ[Add[m, Multiply[-1, n]], 0], NeQ[Add[m, n, p, 2], 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[c, Multiply[d, x]], n], Power[Multiply[f, x], p]], Power[Add[a, Multiply[b, x]], Add[m, Multiply[-1, n]]], x], x]
```

### 1.1.1.3 #60 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting_holds_complex`.
- Review: `IntegerQ[Add[m, Multiply[-1, n]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.3 #20, `OSR.Rubi.rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n.], Power[Multiply[f., x_], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, f, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], IGtQ[Add[m, Multiply[-1, n]], 0], NeQ[Add[m, n, p, 2], 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[c, Multiply[d, x]], n], Power[Multiply[f, x], p]], Power[Add[a, Multiply[b, x]], Add[m, Multiply[-1, n]]], x], x]
```

### 1.1.1.3 #70 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting_holds_real`.
- Review: `IntegerQ[Add[m, Multiply[-1, n]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.3 #20, `OSR.Rubi.rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Multiply[f., x_], p_]], x_]
Rubi tests: {FreeQ[{a, b, c, d, f, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], IGtQ[Add[m, Multiply[-1, n]], 0], NeQ[Add[m, n, p, 2], 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[c, Multiply[d, x]], n], Power[Multiply[f, x], p]], Power[Add[a, Multiply[b, x]], Add[m, Multiply[-1, n]]], x], x]
```

### 1.1.1.3 #70 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting_holds_complex`.
- Review: `IntegerQ[Add[m, Multiply[-1, n]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.3 #20, `OSR.Rubi.rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Multiply[f., x_], p_]], x_]
Rubi tests: {FreeQ[{a, b, c, d, f, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], IGtQ[Add[m, Multiply[-1, n]], 0], NeQ[Add[m, n, p, 2], 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[c, Multiply[d, x]], n], Power[Multiply[f, x], p]], Power[Add[a, Multiply[b, x]], Add[m, Multiply[-1, n]]], x], x]
```
