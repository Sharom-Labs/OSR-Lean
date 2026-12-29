# Chapter04.Section04_03_02_03.ProofsRules001To008OfTanPowerByRewriting: 4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_02_03/ProofsRules001To008OfTanPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.3.2.3 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[n], Not[IntegerQ[p]]]`; `Or[IntegerQ[n], GtQ[g, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.7.9 #13, `OSR.Rubi.rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_real` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules013To014OfLinearPowerByExpansion` (similarity 0.7).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs n ≠ 0 as well; integration.rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate states that.

```
pattern:    Int[Multiply[Power[Multiply[g., tan[Add[e., Multiply[f., x_]]]], p.], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., cot[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], Not[IntegerQ[n]], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[g, Tan[Add[e, Multiply[f, x]]]], n], Power[Add[c, Multiply[d, Cot[Add[e, Multiply[f, x]]]]], n], Power[Power[Add[d, Multiply[c, Tan[Add[e, Multiply[f, x]]]]], n], -1]], Int[Multiply[Power[Multiply[g, Tan[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, n]]], Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Tan[Add[e, Multiply[f, x]]]]], n]], x]]
```

### 4.3.2.3 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[p, q]], Or[IntegerQ[Multiply[Add[q, -1], Power[2, -1]]], Not[IntegerQ[q]]]]`; `Or[IntegerQ[Multiply[p, q]], Or[IntegerQ[Multiply[Add[q, -1], Power[2, -1]]], GtQ[g, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.5 #2, `OSR.Rubi.rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules002To009OfBinomialByExpansion` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., Power[tan[Add[e., Multiply[f., x_]]], q_]], p_], Power[Add[a., Multiply[b., tan[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., tan[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, n, p, q}, x], Not[IntegerQ[p]], Not[And[IntegerQ[m], IntegerQ[n]]]}
result:     Star[Multiply[Power[Multiply[g, Power[Tan[Add[e, Multiply[f, x]]], q]], p], Power[Power[Multiply[g, Tan[Add[e, Multiply[f, x]]]], Multiply[p, q]], -1]], Int[Multiply[Power[Multiply[g, Tan[Add[e, Multiply[f, x]]]], Multiply[p, q]], Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Tan[Add[e, Multiply[f, x]]]]], n]], x]]
```
