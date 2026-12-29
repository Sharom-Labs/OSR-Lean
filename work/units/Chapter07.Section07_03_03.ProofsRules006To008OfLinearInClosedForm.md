# Chapter07.Section07_03_03.ProofsRules006To008OfLinearInClosedForm: 7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p

File: `OSR/Rubi/Chapter07/Section07_03_03/ProofsRules006To008OfLinearInClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.3.3 #6 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm`. Current proof: `OSR.Rubi.rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm_holds_complex`.
- Review: `NeQ[Add[Multiply[c, d], e], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.37).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], 2], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], Log[Multiply[2, Power[Add[1, Multiply[c, x]], -1]]], Power[e, -1]], Multiply[b, Add[a, Multiply[b, Acoth[Multiply[c, x]]]], PolyLog[2, Add[1, Multiply[-1, 2, Power[Add[1, Multiply[c, x]], -1]]]], Power[e, -1]], Multiply[Power[b, 2], PolyLog[3, Add[1, Multiply[-1, 2, Power[Add[1, Multiply[c, x]], -1]]]], Power[Multiply[2, e], -1]], Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]], Power[e, -1]], Multiply[-1, b, Add[a, Multiply[b, Acoth[Multiply[c, x]]]], PolyLog[2, Add[1, Multiply[-1, 2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]]], Power[e, -1]], Multiply[-1, Power[b, 2], PolyLog[3, Add[1, Multiply[-1, 2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]]], Power[Multiply[2, e], -1]]]
```

### 7.3.3 #8 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm`. Current proof: `OSR.Rubi.rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm_holds_complex`.
- Review: `NeQ[Add[Multiply[c, d], e], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.28).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], 3], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 3], Log[Multiply[2, Power[Add[1, Multiply[c, x]], -1]]], Power[e, -1]], Multiply[3, b, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], PolyLog[2, Add[1, Multiply[-1, 2, Power[Add[1, Multiply[c, x]], -1]]]], Power[Multiply[2, e], -1]], Multiply[3, Power[b, 2], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], PolyLog[3, Add[1, Multiply[-1, 2, Power[Add[1, Multiply[c, x]], -1]]]], Power[Multiply[2, e], -1]], Multiply[3, Power[b, 3], PolyLog[4, Add[1, Multiply[-1, 2, Power[Add[1, Multiply[c, x]], -1]]]], Power[Multiply[4, e], -1]], Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 3], Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]], Power[e, -1]], Multiply[-1, 3, b, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], PolyLog[2, Add[1, Multiply[-1, 2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]]], Power[Multiply[2, e], -1]], Multiply[-1, 3, Power[b, 2], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], PolyLog[3, Add[1, Multiply[-1, 2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]]], Power[Multiply[2, e], -1]], Multiply[-1, 3, Power[b, 3], PolyLog[4, Add[1, Multiply[-1, 2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]]], Power[Multiply[4, e], -1]]]
```
