# Chapter04.Section04_07_09.ProofsLocallyConstantFactor: 4.7.9 Active trig functions

File: `OSR/Rubi/Chapter04/Section04_07_09/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.7.9 #90 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[p]`; `IntegerQ[Multiply[2, m]]`; `IntegerQ[Add[n, Multiply[-1, m]]]`; `NeQ[h, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.7.9 #31, `OSR.Rubi.rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_complex` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules031To032OfLinearPowerByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], p.], Power[Add[a_, Multiply[b., Sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., Sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[p], IntegerQ[Multiply[2, m]], IGeQ[Add[n, Multiply[-1, m]], 0]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[c, IntPart[m]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Power[Cos[Add[e, Multiply[f, x]]], Multiply[2, FracPart[m]]], -1]], Int[Multiply[Power[Add[g, Multiply[h, x]], p], Power[Cos[Add[e, Multiply[f, x]]], Multiply[2, m]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]]], x]]
```

### 4.7.9 #91 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting`. Current proof: `OSR.Rubi.rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[p]`; `IntegerQ[Multiply[2, m]]`; `IntegerQ[Add[n, Multiply[-1, m]]]`; `NeQ[h, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.7.9 #31, `OSR.Rubi.rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_complex` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules031To032OfLinearPowerByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], p.], Power[Add[a_, Multiply[b., Cos[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., Cos[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[p], IntegerQ[Multiply[2, m]], IGeQ[Add[n, Multiply[-1, m]], 0]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[c, IntPart[m]], Power[Add[a, Multiply[b, Cos[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Add[c, Multiply[d, Cos[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Power[Sin[Add[e, Multiply[f, x]]], Multiply[2, FracPart[m]]], -1]], Int[Multiply[Power[Add[g, Multiply[h, x]], p], Power[Sin[Add[e, Multiply[f, x]]], Multiply[2, m]], Power[Add[c, Multiply[d, Cos[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]]], x]]
```
