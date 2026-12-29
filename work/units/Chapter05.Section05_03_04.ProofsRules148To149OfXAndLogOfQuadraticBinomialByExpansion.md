# Chapter05.Section05_03_04.ProofsRules148To149OfXAndLogOfQuadraticBinomialByExpansion: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules148To149OfXAndLogOfQuadraticBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.4 #148 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion_holds_complex`.
- Review: `EqQ[g, Multiply[Power[c, 2], f]]`; `Or[NeQ[c, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #141, `OSR.Rubi.rubi05_03_04Rule141ArccotOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.7).

```
pattern:    Int[Multiply[Log[Add[f., Multiply[g., Power[x_, 2]]]], Atan[Multiply[c., x_]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{c, f, g}, x], EqQ[g, Multiply[Power[c, 2], f]]}
result:     Add[Star[Add[Log[Add[f, Multiply[g, Power[x, 2]]]], Multiply[-1, Log[Add[1, Multiply[-1, ImaginaryI, c, x]]]], Multiply[-1, Log[Add[1, Multiply[ImaginaryI, c, x]]]]], Int[Multiply[Atan[Multiply[c, x]], Power[x, -1]], x]], Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[-1, ImaginaryI, c, x]]], 2], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[ImaginaryI, c, x]]], 2], Power[x, -1]], x]]]]
```

### 5.3.4 #149 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion_holds_complex`.
- Review: `EqQ[g, Multiply[Power[c, 2], f]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[Log[Add[f., Multiply[g., Power[x_, 2]]]], Acot[Multiply[c., x_]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{c, f, g}, x], EqQ[g, Multiply[Power[c, 2], f]]}
result:     Add[Star[Add[Log[Add[f, Multiply[g, Power[x, 2]]]], Multiply[-1, Log[Multiply[Power[c, 2], Power[x, 2]]]], Multiply[-1, Log[Add[1, Multiply[-1, ImaginaryI, Power[Multiply[c, x], -1]]]]], Multiply[-1, Log[Add[1, Multiply[ImaginaryI, Power[Multiply[c, x], -1]]]]]], Int[Multiply[Acot[Multiply[c, x]], Power[x, -1]], x]], Int[Multiply[Log[Multiply[Power[c, 2], Power[x, 2]]], Acot[Multiply[c, x]], Power[x, -1]], x], Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[-1, ImaginaryI, Power[Multiply[c, x], -1]]]], 2], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[ImaginaryI, Power[Multiply[c, x], -1]]]], 2], Power[x, -1]], x]]]]
```
