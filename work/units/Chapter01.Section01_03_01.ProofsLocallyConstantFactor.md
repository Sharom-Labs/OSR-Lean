# Chapter01.Section01_03_01.ProofsLocallyConstantFactor: 1.3.1 u (a+b x+c x^2+d x^3)^p

File: `OSR/Rubi/Chapter01/Section01_03_01/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.3.1 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[4, Power[b, 3]], Multiply[27, Power[a, 2], d]], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #35, `OSR.Rubi.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a_, Multiply[b., x_], Multiply[d., Power[x_, 3]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, p}, x], EqQ[Add[Multiply[4, Power[b, 3]], Multiply[27, Power[a, 2], d]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[d, Power[x, 3]]], p], Power[Multiply[Power[Add[Multiply[3, a], Multiply[-1, b, x]], p], Power[Add[Multiply[3, a], Multiply[2, b, x]], Multiply[2, p]]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Add[Multiply[3, a], Multiply[-1, b, x]], p], Power[Add[Multiply[3, a], Multiply[2, b, x]], Multiply[2, p]]], x]]
```

### 1.3.1 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[b, 2], Power[c, 2]], Multiply[-1, 4, a, Power[c, 3]], Multiply[-1, 4, Power[b, 3], d], Multiply[18, a, b, c, d], Multiply[-1, 27, Power[a, 2], Power[d, 2]]], 0]`; `NeQ[Add[Power[c, 2], Multiply[-1, 3, b, d]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #93, `OSR.Rubi.rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[d., Power[x_, 3]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], NeQ[Add[Power[c, 2], Multiply[-1, 3, b, d]], 0], EqQ[Add[Multiply[Power[b, 2], Power[c, 2]], Multiply[-1, 4, a, Power[c, 3]], Multiply[-1, 4, Power[b, 3], d], Multiply[18, a, b, c, d], Multiply[-1, 27, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]], Multiply[d, Power[x, 3]]], p], Power[Multiply[Power[Add[Power[c, 3], Multiply[-1, 4, b, c, d], Multiply[9, a, Power[d, 2]], Multiply[d, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], p], Power[Add[Multiply[b, c], Multiply[-1, 9, a, d], Multiply[2, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], Multiply[2, p]]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Add[Power[c, 3], Multiply[-1, 4, b, c, d], Multiply[9, a, Power[d, 2]], Multiply[d, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], p], Power[Add[Multiply[b, c], Multiply[-1, 9, a, d], Multiply[2, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], Multiply[2, p]]], x]]
```

### 1.3.1 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_03_01Rule003CubicPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule003CubicPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[4, Power[b, 3]], Multiply[27, Power[a, 2], d]], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #141, `OSR.Rubi.rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.73).

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[d., Power[x_, 3]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, d, p}, x], EqQ[Add[Multiply[4, Power[b, 3]], Multiply[27, Power[a, 2], d]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[d, Power[x, 3]]], p], Power[Multiply[Power[Add[Multiply[3, a], Multiply[-1, b, x]], p], Power[Add[Multiply[3, a], Multiply[2, b, x]], Multiply[2, p]]], -1]], Int[Multiply[Power[Add[Multiply[3, a], Multiply[-1, b, x]], p], Power[Add[Multiply[3, a], Multiply[2, b, x]], Multiply[2, p]]], x]]
```
