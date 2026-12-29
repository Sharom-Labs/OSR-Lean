# Chapter04.Section04_03_02_01.ProofsRules020To060OfPowerOfLinearInTanByRewriting: 4.3.2.1 (a+b tan)^m (c+d tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_02_01/ProofsRules020To060OfPowerOfLinearInTanByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.3.2.1 #59 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.2.1 #24, `OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., tan[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., tan[Add[e., Multiply[f., x_]]]], p_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], Not[IntegerQ[n]], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Tan[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Tan[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Tan[Add[e, Multiply[f, x]]]], Multiply[n, p]]], x]]
```

### 4.3.2.1 #60 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.2.1 #24, `OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction` (similarity 0.51).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., cot[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., cot[Add[e., Multiply[f., x_]]]], p_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], Not[IntegerQ[n]], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Cot[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Cot[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Cot[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Cot[Add[e, Multiply[f, x]]]], Multiply[n, p]]], x]]
```
