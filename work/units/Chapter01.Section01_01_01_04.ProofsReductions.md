# Chapter01.Section01_01_01_04.ProofsReductions: 1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q

File: `OSR/Rubi/Chapter01/Section01_01_01_04/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 1.1.1.4 #21 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction`. Current proof: `OSR.Rubi.rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[h, 0]`; `NeQ[Add[Multiply[2, m], 5], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #30, `OSR.Rubi.rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRootQuotient` (similarity 0.86).
  Reason: Over ℂ see the variant off the branch cuts.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Sqrt[Add[c., Multiply[d., x_]]], Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m}, x], IntegerQ[Multiply[2, m]], Not[LtQ[m, -1]]}
result:     Add[Multiply[2, Power[Add[a, Multiply[b, x]], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]], Power[Multiply[b, Add[Multiply[2, m], 5]], -1]], Multiply[1, Power[Multiply[b, Add[Multiply[2, m], 5]], -1], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1], Simp[Add[Multiply[3, b, c, e, g], Multiply[-1, a, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[2, Add[Multiply[b, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[-1, a, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], x], Multiply[-1, Add[Multiply[3, a, d, f, h], Multiply[-1, b, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], Power[x, 2]]], x]], x]]]
```

### 1.1.1.4 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction`. Current proof: `OSR.Rubi.rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[h, 0]`; `NeQ[Add[Multiply[2, m], 5], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #30, `OSR.Rubi.rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRootQuotient` (similarity 0.85).
  Reason: Over ℂ see the variant off the branch cuts.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Sqrt[Add[c., Multiply[d., x_]]], Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], x_]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m}, x], IntegerQ[Multiply[2, m]], Not[LtQ[m, -1]]}
result:     Add[Multiply[2, Power[Add[a, Multiply[b, x]], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]], Power[Multiply[b, Add[Multiply[2, m], 5]], -1]], Star[Multiply[1, Power[Multiply[b, Add[Multiply[2, m], 5]], -1]], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1], Simp[Add[Multiply[3, b, c, e, g], Multiply[-1, a, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[2, Add[Multiply[b, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[-1, a, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], x], Multiply[-1, Add[Multiply[3, a, d, f, h], Multiply[-1, b, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], Power[x, 2]]], x]], x]]]
```

### 1.1.1.4 #39 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_real`.
- Review: `IntegerQ[Add[n, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #28, `OSR.Rubi.rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n_], Power[Multiply[Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h}, x], IntegerQ[m], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]}
result:     Int[ExpandIntegrand[Multiply[1, Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1]], Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], Add[n, Multiply[1, Power[2, -1]]]]], x], x]
```

### 1.1.1.4 #39 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_complex`.
- Review: `IntegerQ[Add[n, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #28, `OSR.Rubi.rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n_], Power[Multiply[Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h}, x], IntegerQ[m], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]}
result:     Int[ExpandIntegrand[Multiply[1, Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1]], Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], Add[n, Multiply[1, Power[2, -1]]]]], x], x]
```

### 1.1.1.4 #41 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_real`.
- Review: `IntegerQ[Add[n, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #28, `OSR.Rubi.rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n_], Power[Multiply[Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], -1]], x_]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h}, x], IntegerQ[m], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]}
result:     Int[ExpandIntegrand[Multiply[1, Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1]], Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], Add[n, Multiply[1, Power[2, -1]]]]], x], x]
```

### 1.1.1.4 #41 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_complex`.
- Review: `IntegerQ[Add[n, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #28, `OSR.Rubi.rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n_], Power[Multiply[Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], -1]], x_]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h}, x], IntegerQ[m], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]}
result:     Int[ExpandIntegrand[Multiply[1, Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1]], Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], Add[n, Multiply[1, Power[2, -1]]]]], x], x]
```

### 1.1.1.4 #21 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction`. Current proof: `OSR.Rubi.rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[h, 0]`; `NeQ[Add[Multiply[2, m], 5], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #4, `OSR.Rubi.rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules001To004OfTwoLinearPowersAndTwoLinears` (similarity 0.52).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Sqrt[Add[c., Multiply[d., x_]]], Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], x_]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m}, x], IntegerQ[Multiply[2, m]], Not[LtQ[m, -1]]}
result:     Add[Multiply[2, Power[Add[a, Multiply[b, x]], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]], Power[Multiply[b, Add[Multiply[2, m], 5]], -1]], Star[Multiply[1, Power[Multiply[b, Add[Multiply[2, m], 5]], -1]], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1], Simp[Add[Multiply[3, b, c, e, g], Multiply[-1, a, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[2, Add[Multiply[b, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[-1, a, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], x], Multiply[-1, Add[Multiply[3, a, d, f, h], Multiply[-1, b, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], Power[x, 2]]], x]], x]]]
```

### 1.1.1.4 #21 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction`. Current proof: `OSR.Rubi.rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[h, 0]`; `NeQ[Add[Multiply[2, m], 5], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.4 #4, `OSR.Rubi.rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules001To004OfTwoLinearPowersAndTwoLinears` (similarity 0.51).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Sqrt[Add[c., Multiply[d., x_]]], Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m}, x], IntegerQ[Multiply[2, m]], Not[LtQ[m, -1]]}
result:     Add[Multiply[2, Power[Add[a, Multiply[b, x]], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]], Power[Multiply[b, Add[Multiply[2, m], 5]], -1]], Multiply[1, Power[Multiply[b, Add[Multiply[2, m], 5]], -1], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1], Simp[Add[Multiply[3, b, c, e, g], Multiply[-1, a, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[2, Add[Multiply[b, Add[Multiply[d, e, g], Multiply[c, f, g], Multiply[c, e, h]]], Multiply[-1, a, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], x], Multiply[-1, Add[Multiply[3, a, d, f, h], Multiply[-1, b, Add[Multiply[d, f, g], Multiply[d, e, h], Multiply[c, f, h]]]], Power[x, 2]]], x]], x]]]
```
