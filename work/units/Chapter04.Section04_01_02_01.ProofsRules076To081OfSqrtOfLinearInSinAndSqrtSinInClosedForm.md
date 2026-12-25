# Chapter04.Section04_01_02_01.ProofsRules076To081OfSqrtOfLinearInSinAndSqrtSinInClosedForm: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules076To081OfSqrtOfLinearInSinAndSqrtSinInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.1 #76 `rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_holds_real_integer_exponents`, `rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticPi.
- Closest proved rule: 4.1.2.1 #76, `OSR.Rubi.rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules076To081OfSqrtOfLinearInSinAndSqrtSinInClosedForm` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + csc(e + f x) is not 0 or a negative real number and 1 + (-1) csc(e + f x) is not 0 or a negative real number and c (1 + (-1) csc(e + f x)) (c + d)^(-1) is not 0 or a negative real number and c (1 + csc(e + f x)) (c + (-1) d)^(-1) is not 0 or…

```
pattern:    Int[Multiply[Sqrt[Multiply[b., sin[Add[e., Multiply[f., x_]]]]], Power[Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{b, c, d, e, f}, x], GtQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], PosQ[Multiply[Add[c, d], Power[b, -1]]], GtQ[Power[c, 2], 0]}
result:     Multiply[2, c, Rt[Multiply[b, Add[c, d]], 2], Tan[Add[e, Multiply[f, x]]], Sqrt[Add[1, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Add[1, Multiply[-1, Csc[Add[e, Multiply[f, x]]]]]], Power[Multiply[d, f, Sqrt[Add[Power[c, 2], Multiply[-1, Power[d, 2]]]]], -1], EllipticPi[Multiply[Add[c, d], Power[d, -1]], Asin[Multiply[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1], Power[Rt[Multiply[Add[c, d], Power[b, -1]], 2], -1]]], Multiply[-1, Add[c, d], Power[Add[c, Multiply[-1, d]], -1]]]]
```
