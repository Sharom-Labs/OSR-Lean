# Chapter04.Section04_01_07.ProofsRules007To074OfPowerOfBinomialInSin: 4.1.7 (d trig)^m (a+b (c sin)^n)^p

File: `OSR/Rubi/Chapter04/Section04_01_07/ProofsRules007To074OfPowerOfBinomialInSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.7 #40 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_07Rule040FunctionTimesSinPowerRewriting`. Current proof: `OSR.Rubi.rubi04_01_07Rule040FunctionTimesSinPowerRewriting_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[n, -1], Power[2, -1]]], Not[IntegerQ[n]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[n]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #141, `OSR.Rubi.rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.57).

```
pattern:    Int[Multiply[u., Power[Multiply[b., Power[Multiply[c., sin[Add[e., Multiply[f., x_]]]], n_]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, e, f, n, p}, x], Not[IntegerQ[p]], Not[IntegerQ[n]], Or[EqQ[u, 1], MatchQ[u, Condition[Power[Multiply[d., trig_[Add[e, Multiply[f, x]]]], m.], And[FreeQ[{d, m}, x], MemberQ[{sin, cos, tan, cot, sec, csc}, trig]]]]]}
result:     Star[Multiply[Power[b, IntPart[p]], Power[Multiply[b, Power[Multiply[c, Sin[Add[e, Multiply[f, x]]]], n]], FracPart[p]], Power[Power[Multiply[c, Sin[Add[e, Multiply[f, x]]]], Multiply[n, FracPart[p]]], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[c, Sin[Add[e, Multiply[f, x]]]], Multiply[n, p]]], x]]
```
