# Chapter07.Section07_03_03.ProofsRules003To004OfLinearByReduction: 7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p

File: `OSR/Rubi/Chapter07/Section07_03_03/ProofsRules003To004OfLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.3.3 #3 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Rule003LinearInArctanhOverLinearReduction`. Current proof: `OSR.Rubi.rubi07_03_03Rule003LinearInArctanhOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #13, `OSR.Rubi.rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.48).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[-1, Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Log[Multiply[2, Power[Add[1, Multiply[c, x]], -1]]], Power[e, -1]], Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, Power[Add[1, Multiply[c, x]], -1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]], Multiply[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]], Power[e, -1]], Multiply[-1, Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.3 #4 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Rule004LinearInArccothOverLinearReduction`. Current proof: `OSR.Rubi.rubi07_03_03Rule004LinearInArccothOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.48).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[-1, Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Log[Multiply[2, Power[Add[1, Multiply[c, x]], -1]]], Power[e, -1]], Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, Power[Add[1, Multiply[c, x]], -1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]], Multiply[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]], Power[e, -1]], Multiply[-1, Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```
