# Chapter04.Section04_03_07.ProofsRules001To025OfPowerOfBinomialInTanByRewriting: 4.3.7 (d trig)^m (a+b (c tan)^n)^p

File: `OSR/Rubi/Chapter04/Section04_03_07/ProofsRules001To025OfPowerOfBinomialInTanByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.3.7 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_07Rule003FunctionTimesTanPowerRewriting`. Current proof: `OSR.Rubi.rubi04_03_07Rule003FunctionTimesTanPowerRewriting_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[n, -1], Power[2, -1]]], Not[IntegerQ[n]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[n]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.2.1 #24, `OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction` (similarity 0.57).

```
pattern:    Int[Multiply[u., Power[Multiply[b., Power[Multiply[c., tan[Add[e., Multiply[f., x_]]]], n_]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, e, f, n, p}, x], Not[IntegerQ[p]], Not[IntegerQ[n]], Or[EqQ[u, 1], MatchQ[u, Condition[Power[Multiply[d., trig_[Add[e, Multiply[f, x]]]], m.], And[FreeQ[{d, m}, x], MemberQ[{sin, cos, tan, cot, sec, csc}, trig]]]]]}
result:     Star[Multiply[Power[b, IntPart[p]], Power[Multiply[b, Power[Multiply[c, Tan[Add[e, Multiply[f, x]]]], n]], FracPart[p]], Power[Power[Multiply[c, Tan[Add[e, Multiply[f, x]]]], Multiply[n, FracPart[p]]], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[c, Tan[Add[e, Multiply[f, x]]]], Multiply[n, p]]], x]]
```
