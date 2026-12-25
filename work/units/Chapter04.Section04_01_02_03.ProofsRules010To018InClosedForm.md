# Chapter04.Section04_01_02_03.ProofsRules010To018InClosedForm: 4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_03/ProofsRules010To018InClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.3 #10 `rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm_holds_real_integer_exponents`, `rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticPi.
- Closest proved rule: 4.1.2.3 #10, `OSR.Rubi.rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules010To018InClosedForm` (similarity 1.0).
- Finding: branch cut over C: stated where (-1) cot(e + f x)^2 is not 0 or a negative real number and (b + a csc(e + f x)) (a + b)^(-1) is not 0 or a negative real number and (d + c csc(e + f x)) (c + d)^(-1) is not 0 or a negative real number; the rule claims nothing at the other points…

```
pattern:    Int[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Multiply[2, Sqrt[Multiply[-1, Power[Cot[Add[e, Multiply[f, x]]], 2]]], Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[f, Add[c, d], Cot[Add[e, Multiply[f, x]]], Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]]], -1], Sqrt[Multiply[Add[b, Multiply[a, Csc[Add[e, Multiply[f, x]]]]], Power[Add[a, b], -1]]], EllipticPi[Multiply[2, c, Power[Add[c, d], -1]], Asin[Multiply[Sqrt[Add[1, Multiply[-1, Csc[Add[e, Multiply[f, x]]]]]], Power[Sqrt[2], -1]]], Multiply[2, a, Power[Add[a, b], -1]]]]
```
