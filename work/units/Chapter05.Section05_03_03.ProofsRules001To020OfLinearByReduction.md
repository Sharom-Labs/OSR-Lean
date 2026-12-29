# Chapter05.Section05_03_03.ProofsRules001To020OfLinearByReduction: 5.3.3 (d+e x)^m (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_03/ProofsRules001To020OfLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.3 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[e, -1]], Multiply[-1, Star[Multiply[b, c, p, Power[e, -1]], Int[Multiply[Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 5.3.3 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[e, -1]], Star[Multiply[b, c, p, Power[e, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 5.3.3 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule003LinearInArctanOverLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_03Rule003LinearInArctanOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #39, `OSR.Rubi.rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules035To039OfLinearPowerByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]}
result:     Add[Multiply[-1, Add[a, Multiply[b, Atan[Multiply[c, x]]]], Log[Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]], Power[e, -1]], Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]], Multiply[Add[a, Multiply[b, Atan[Multiply[c, x]]]], Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]], Power[e, -1]], Multiply[-1, Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 5.3.3 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule004LinearInArccotOverLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_03Rule004LinearInArccotOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #39, `OSR.Rubi.rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules035To039OfLinearPowerByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]}
result:     Add[Multiply[-1, Add[a, Multiply[b, Acot[Multiply[c, x]]]], Log[Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]], Power[e, -1]], Multiply[-1, Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]], Multiply[Add[a, Multiply[b, Acot[Multiply[c, x]]]], Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]], Power[e, -1]], Star[Multiply[b, c, Power[e, -1]], Int[Multiply[Log[Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]
```
