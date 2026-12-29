# Chapter05.Section05_03_03.ProofsRules013To014OfLinearByReduction: 5.3.3 (d+e x)^m (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_03/ProofsRules013To014OfLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.3 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction_holds_complex`.
- Review: `NeQ[e, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #13, `OSR.Rubi.rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.91).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IntegerQ[n]}
result:     Add[Multiply[Log[Add[d, Multiply[e, x]]], Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], Power[e, -1]], Multiply[-1, Star[Multiply[b, c, n, Power[e, -1]], Int[Multiply[Power[x, Add[n, Multiply[-1, 1]]], Log[Add[d, Multiply[e, x]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]]
```

### 5.3.3 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction_holds_complex`.
- Review: `NeQ[e, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #13, `OSR.Rubi.rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.89).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IntegerQ[n]}
result:     Add[Multiply[Log[Add[d, Multiply[e, x]]], Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], Power[e, -1]], Star[Multiply[b, c, n, Power[e, -1]], Int[Multiply[Power[x, Add[n, Multiply[-1, 1]]], Log[Add[d, Multiply[e, x]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]
```
