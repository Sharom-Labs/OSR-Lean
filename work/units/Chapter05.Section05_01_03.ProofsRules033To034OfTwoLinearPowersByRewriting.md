# Chapter05.Section05_01_03.ProofsRules033To034OfTwoLinearPowersByRewriting: 5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_03/ProofsRules033To034OfTwoLinearPowersByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.1.3 #33 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[e, f], Multiply[d, g]], 0]`; `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `IntegerQ[Add[p, Multiply[-1, q]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #81, `OSR.Rubi.rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules073To082WithPowersOfLinear` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0]}
result:     Star[Multiply[Power[Add[d, Multiply[e, x]], q], Power[Add[f, Multiply[g, x]], q], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]]
```

### 5.1.3 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[e, f], Multiply[d, g]], 0]`; `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `IntegerQ[Add[p, Multiply[-1, q]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #81, `OSR.Rubi.rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules073To082WithPowersOfLinear` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0]}
result:     Star[Multiply[Power[Add[d, Multiply[e, x]], q], Power[Add[f, Multiply[g, x]], q], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]]
```

### 5.1.3 #34 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[e, f], Multiply[d, g]], 0]`; `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `IntegerQ[Add[p, Multiply[-1, q]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #81, `OSR.Rubi.rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules073To082WithPowersOfLinear` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0]}
result:     Star[Multiply[Power[Add[d, Multiply[e, x]], q], Power[Add[f, Multiply[g, x]], q], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]]
```

### 5.1.3 #34 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[e, f], Multiply[d, g]], 0]`; `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `IntegerQ[Add[p, Multiply[-1, q]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #81, `OSR.Rubi.rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules073To082WithPowersOfLinear` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0]}
result:     Star[Multiply[Power[Add[d, Multiply[e, x]], q], Power[Add[f, Multiply[g, x]], q], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]]
```
