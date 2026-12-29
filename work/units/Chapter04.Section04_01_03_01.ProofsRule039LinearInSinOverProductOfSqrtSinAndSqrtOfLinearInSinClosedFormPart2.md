# Chapter04.Section04_01_03_01.ProofsRule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPart2: 4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)

File: `OSR/Rubi/Chapter04/Section04_01_03_01/ProofsRule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPart2.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.3.1 #39 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm_holds_real`.
- Review: `GtQ[Power[a, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for a = 0. Over ℂ the formula also holds for imaginary a in the other parts of the plane.
- Closest exact range: 4.1.2.3 #7, `OSR.Rubi.rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (similarity 0.64).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Sqrt[sin[Add[e., Multiply[f., x_]]]], Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, A, B}, x], GtQ[b, 0], GtQ[Add[Power[b, 2], Multiply[-1, Power[a, 2]]], 0], EqQ[A, B]}
result:     Multiply[4, A, Power[Multiply[f, Sqrt[Add[a, b]]], -1], EllipticPi[-1, Multiply[-1, Asin[Multiply[Cos[Add[e, Multiply[f, x]]], Power[Add[1, Sin[Add[e, Multiply[f, x]]]], -1]]]], Multiply[-1, Add[a, Multiply[-1, b]], Power[Add[a, b], -1]]]]
```

### 4.1.3.1 #39 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm_holds_complex`.
- Review: `GtQ[Power[a, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for a = 0. Over ℂ the formula also holds for imaginary a in the other parts of the plane.
- Closest exact range: 4.1.2.3 #7, `OSR.Rubi.rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (similarity 0.64).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Sqrt[sin[Add[e., Multiply[f., x_]]]], Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, A, B}, x], GtQ[b, 0], GtQ[Add[Power[b, 2], Multiply[-1, Power[a, 2]]], 0], EqQ[A, B]}
result:     Multiply[4, A, Power[Multiply[f, Sqrt[Add[a, b]]], -1], EllipticPi[-1, Multiply[-1, Asin[Multiply[Cos[Add[e, Multiply[f, x]]], Power[Add[1, Sin[Add[e, Multiply[f, x]]]], -1]]]], Multiply[-1, Add[a, Multiply[-1, b]], Power[Add[a, b], -1]]]]
```
