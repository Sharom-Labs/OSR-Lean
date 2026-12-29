# Chapter01.Section01_02_01_02.ProofsLocallyConstantFactorVersion4_16Rules018To047OfQuadraticPowerByRewriting: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsLocallyConstantFactorVersion4_16Rules018To047OfQuadraticPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.2 #18 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_real`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[m]`; `EqQ[Add[m, Multiply[-1, 2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], IGtQ[m, 0], EqQ[Add[m, Multiply[-1, 2, p], 1], 0]}
result:     Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[c, IntPart[p]], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, FracPart[p]]]], -1], Int[ExpandLinearProduct[Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, p]], Power[Add[d, Multiply[e, x]], m], Multiply[b, Power[2, -1]], c, x], x]]
```

### 1.2.1.2 #18 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[m]`; `EqQ[Add[m, Multiply[-1, 2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], IGtQ[m, 0], EqQ[Add[m, Multiply[-1, 2, p], 1], 0]}
result:     Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[c, IntPart[p]], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, FracPart[p]]]], -1], Int[ExpandLinearProduct[Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, p]], Power[Add[d, Multiply[e, x]], m], Multiply[b, Power[2, -1]], c, x], x]]
```

### 1.2.1.2 #19 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #12, `OSR.Rubi.rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.7).
  Reason: If p (2 c d - b e) ≠ 0, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[c, IntPart[p]], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, p]]], x]]
```

### 1.2.1.2 #47 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, e, m}, x], Not[IntegerQ[p]]}
result:     Multiply[Power[Multiply[e, x], m], Power[Add[Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[Power[x, Add[m, p]], Power[Add[b, Multiply[c, x]], p]], -1], Int[Multiply[Power[x, Add[m, p]], Power[Add[b, Multiply[c, x]], p]], x]]
```
