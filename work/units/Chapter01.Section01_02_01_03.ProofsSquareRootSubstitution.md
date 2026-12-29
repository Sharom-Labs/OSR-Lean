# Chapter01.Section01_02_01_03.ProofsSquareRootSubstitution: 1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_03/ProofsSquareRootSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.3 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution_holds_real`.
- Review: `Not[IntegerQ[m]]`; `IntegerQ[n]`; `IntegerQ[p]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.2.1.3 #82, `OSR.Rubi.rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules073To082WithPowersOfLinear` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], IGtQ[p, 0], ILtQ[n, 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[Power[e, Add[n, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Add[Multiply[e, f], Multiply[-1, d, g], Multiply[g, Power[x, 2]]], n], Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]], Multiply[-1, Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[x, 2]], Multiply[c, Power[x, 4]]], p]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```

### 1.2.1.3 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution_holds_complex`.
- Review: `Not[IntegerQ[m]]`; `IntegerQ[n]`; `IntegerQ[p]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.2.1.3 #82, `OSR.Rubi.rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules073To082WithPowersOfLinear` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], IGtQ[p, 0], ILtQ[n, 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[2, Power[Power[e, Add[n, Multiply[2, p], 1]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Add[Multiply[e, f], Multiply[-1, d, g], Multiply[g, Power[x, 2]]], n], Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]], Multiply[-1, Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[x, 2]], Multiply[c, Power[x, 4]]], p]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```
