# Chapter04.Section04_01_02_01.ProofsRules030To031OfTwoPowersOfLinearInSinByReduction: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules030To031OfTwoPowersOfLinearInSinByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.2.1 #30 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[Add[m, n], 0]`; `EqQ[Multiply[Multiply[b, Add[m, -2]], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If a power with an integer exponent also has its usual value at base 0, the rule needs m ≠ 0 and m ≠ 1 as well; integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate states that.
- Closest exact range: 4.1.2.1 #11, `OSR.Rubi.rubi04_01_02_01Rule011TwoPowersOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules010To013WithPowersOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], GtQ[m, 1], Not[LtQ[n, -1]], Or[Or[IntegersQ[Multiply[2, m], Multiply[2, n]], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]], And[IntegerQ[m], EqQ[c, 0]]]}
result:     Add[Multiply[-1, Power[b, 2], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 2]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Power[Multiply[d, f, Add[m, n]], -1]], Star[Multiply[1, Power[Multiply[d, Add[m, n]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 2]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Simp[Add[Multiply[a, b, c, Add[m, Multiply[-1, 2]]], Multiply[Power[b, 2], d, Add[n, 1]], Multiply[Power[a, 2], d, Add[m, n]], Multiply[-1, b, Add[Multiply[b, c, Add[m, Multiply[-1, 1]]], Multiply[-1, a, d, Add[Multiply[3, m], Multiply[2, n], Multiply[-1, 2]]]], Sin[Add[e, Multiply[f, x]]]]], x]], x]]]
```

### 4.1.2.1 #30 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[Add[m, n], 0]`; `EqQ[Multiply[Multiply[b, Add[m, -2]], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If a power with an integer exponent also has its usual value at base 0, the rule needs m ≠ 0 and m ≠ 1 as well; integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate states that.
- Closest exact range: 4.1.2.1 #28, `OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], GtQ[m, 1], Not[LtQ[n, -1]], Or[Or[IntegersQ[Multiply[2, m], Multiply[2, n]], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]], And[IntegerQ[m], EqQ[c, 0]]]}
result:     Add[Multiply[-1, Power[b, 2], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 2]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Power[Multiply[d, f, Add[m, n]], -1]], Star[Multiply[1, Power[Multiply[d, Add[m, n]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 2]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Simp[Add[Multiply[a, b, c, Add[m, Multiply[-1, 2]]], Multiply[Power[b, 2], d, Add[n, 1]], Multiply[Power[a, 2], d, Add[m, n]], Multiply[-1, b, Add[Multiply[b, c, Add[m, Multiply[-1, 1]]], Multiply[-1, a, d, Add[Multiply[3, m], Multiply[2, n], Multiply[-1, 2]]]], Sin[Add[e, Multiply[f, x]]]]], x]], x]]]
```
