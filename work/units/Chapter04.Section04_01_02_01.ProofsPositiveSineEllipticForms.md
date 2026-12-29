# Chapter04.Section04_01_02_01.ProofsPositiveSineEllipticForms: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsPositiveSineEllipticForms.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.2.1 #76 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_holds_complex`.
- Review: `GtQ[Power[d, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ the formula also holds for imaginary d in the other parts of the plane.
- Closest exact range: 4.1.2.1 #28, `OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction` (similarity 0.64).

```
pattern:    Int[Multiply[Sqrt[Multiply[b., sin[Add[e., Multiply[f., x_]]]]], Power[Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f}, x], GtQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], PosQ[Multiply[Add[c, d], Power[b, -1]]], GtQ[Power[c, 2], 0]}
result:     Multiply[2, c, Rt[Multiply[b, Add[c, d]], 2], Tan[Add[e, Multiply[f, x]]], Sqrt[Add[1, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Add[1, Multiply[-1, Csc[Add[e, Multiply[f, x]]]]]], Power[Multiply[d, f, Sqrt[Add[Power[c, 2], Multiply[-1, Power[d, 2]]]]], -1], EllipticPi[Multiply[Add[c, d], Power[d, -1]], Asin[Multiply[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1], Power[Rt[Multiply[Add[c, d], Power[b, -1]], 2], -1]]], Multiply[-1, Add[c, d], Power[Add[c, Multiply[-1, d]], -1]]]]
```
