# Chapter04.Section04_05_01_02.ProofsRules005To086OfCscPowerAndPowerOfLinearInCscByRewriting: 4.5.1.2 (d sec)^n (a+b sec)^m

File: `OSR/Rubi/Chapter04/Section04_05_01_02/ProofsRules005To086OfCscPowerAndPowerOfLinearInCscByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.5.1.2 #42 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[a, 0]]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.1.2 #26, `OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules026To028OfPowerOfLinearInCscAndCscPowerByReduction` (similarity 0.7).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs d ≠ 0 as well; integration.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate states that.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[m]], Not[GtQ[a, 0]]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Power[Add[1, Multiply[b, Power[a, -1], Csc[Add[e, Multiply[f, x]]]]], FracPart[m]], -1]], Int[Multiply[Power[Add[1, Multiply[b, Power[a, -1], Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], n]], x]]
```
