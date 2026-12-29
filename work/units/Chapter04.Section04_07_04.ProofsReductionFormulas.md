# Chapter04.Section04_07_04.ProofsReductionFormulas: 4.7.4 (c trig)^m (d trig)^n

File: `OSR/Rubi/Chapter04/Section04_07_04/ProofsReductionFormulas.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.7.4 #47 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction`. Current proof: `OSR.Rubi.rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Multiply[d, Power[b, -1]], 2]`; `NeQ[Add[m, p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #20, `OSR.Rubi.rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules019To022OfCosPower` (similarity 0.93).

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m_], Power[Multiply[f., sin[Add[a., Multiply[b., x_]]]], n.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]], LtQ[m, -1], GtQ[n, 0], LtQ[p, -1], NeQ[Add[m, n, Multiply[2, p], 2], 0], NeQ[Add[m, p, 1], 0], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Multiply[-1, Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], Add[n, 1]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[b, e, f, Add[m, p, 1]], -1]], Star[Multiply[f, Add[m, n, Multiply[2, p], 2], Power[Multiply[2, e, g, Add[m, p, 1]], -1]], Int[Multiply[Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], Add[p, 1]]], x]]]
```

### 4.7.4 #48 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction`. Current proof: `OSR.Rubi.rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Multiply[d, Power[b, -1]], 2]`; `NeQ[Add[m, p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #20, `OSR.Rubi.rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules019To022OfCosPower` (similarity 0.93).

```
pattern:    Int[Multiply[Power[Multiply[e., sin[Add[a., Multiply[b., x_]]]], m_], Power[Multiply[f., cos[Add[a., Multiply[b., x_]]]], n.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]], LtQ[m, -1], GtQ[n, 0], LtQ[p, -1], NeQ[Add[m, n, Multiply[2, p], 2], 0], NeQ[Add[m, p, 1], 0], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Multiply[Power[Multiply[e, Sin[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Cos[Add[a, Multiply[b, x]]]], Add[n, 1]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[b, e, f, Add[m, p, 1]], -1]], Star[Multiply[f, Add[m, n, Multiply[2, p], 2], Power[Multiply[2, e, g, Add[m, p, 1]], -1]], Int[Multiply[Power[Multiply[e, Sin[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Cos[Add[a, Multiply[b, x]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], Add[p, 1]]], x]]]
```

### 4.7.4 #47 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction`. Current proof: `OSR.Rubi.rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Multiply[d, Power[b, -1]], 2]`; `NeQ[Add[m, p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.4.2 #12, `OSR.Rubi.rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules011To012OfTwoPowersOfLinearInSinByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m_], Power[Multiply[f., sin[Add[a., Multiply[b., x_]]]], n.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]], LtQ[m, -1], GtQ[n, 0], LtQ[p, -1], NeQ[Add[m, n, Multiply[2, p], 2], 0], NeQ[Add[m, p, 1], 0], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Multiply[-1, Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], Add[n, 1]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[b, e, f, Add[m, p, 1]], -1]], Star[Multiply[f, Add[m, n, Multiply[2, p], 2], Power[Multiply[2, e, g, Add[m, p, 1]], -1]], Int[Multiply[Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], Add[p, 1]]], x]]]
```

### 4.7.4 #48 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction`. Current proof: `OSR.Rubi.rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Multiply[d, Power[b, -1]], 2]`; `NeQ[Add[m, p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.4.2 #12, `OSR.Rubi.rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules011To012OfTwoPowersOfLinearInSinByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[e., sin[Add[a., Multiply[b., x_]]]], m_], Power[Multiply[f., cos[Add[a., Multiply[b., x_]]]], n.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]], LtQ[m, -1], GtQ[n, 0], LtQ[p, -1], NeQ[Add[m, n, Multiply[2, p], 2], 0], NeQ[Add[m, p, 1], 0], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Multiply[Power[Multiply[e, Sin[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Cos[Add[a, Multiply[b, x]]]], Add[n, 1]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[b, e, f, Add[m, p, 1]], -1]], Star[Multiply[f, Add[m, n, Multiply[2, p], 2], Power[Multiply[2, e, g, Add[m, p, 1]], -1]], Int[Multiply[Power[Multiply[e, Sin[Add[a, Multiply[b, x]]]], Add[m, 1]], Power[Multiply[f, Cos[Add[a, Multiply[b, x]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], Add[p, 1]]], x]]]
```
