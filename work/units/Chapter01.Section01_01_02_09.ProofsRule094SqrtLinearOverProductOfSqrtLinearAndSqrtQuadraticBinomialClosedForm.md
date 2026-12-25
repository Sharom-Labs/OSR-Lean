# Chapter01.Section01_01_02_09.ProofsRule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm: 1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_09/ProofsRule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.9 #94 `rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticPi.
- Closest proved rule: 1.1.2.9 #94, `OSR.Rubi.rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm` (similarity 1.0).
- Finding: branch cut over C: stated where (-1) root((-4) a c, 2) + 2 c x is not 0 or a negative real number and (e f + (-1) d g) (root((-4) a c, 2) + 2 c x) ((2 c f + (-1) g root((-4) a c, 2)) (d + e x))^(-1) is not 0 or a negative real number and (e f + (-1) d g) (2 a + root((-4) a c, …

```
pattern:    Int[Multiply[Sqrt[Add[d., Multiply[e., x_]]], Power[Multiply[Sqrt[Add[f., Multiply[g., x_]]], Sqrt[Add[a_, Multiply[c., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g}, x]}
result:     With[{Set[q, Rt[Multiply[-4, a, c], 2]]}, Multiply[Sqrt[2], Sqrt[Add[Multiply[2, c, f], Multiply[-1, g, q]]], Sqrt[Add[Multiply[-1, q], Multiply[2, c, x]]], Add[d, Multiply[e, x]], Sqrt[Multiply[Add[Multiply[e, f], Multiply[-1, d, g]], Add[q, Multiply[2, c, x]], Power[Multiply[Add[Multiply[2, c, f], Multiply[-1, g, q]], Add[d, Multiply[e, x]]], -1]]], Sqrt[Multiply[Add[Multiply[e, f], Multiply[-1, d, g]], Add[Multiply[2, a], Multiply[q, x]], Power[Multiply[Add[Multiply[q, f], Multiply[-1, 2, a, g]], Add[d, Multiply[e, x]]], -1]]], Power[Multiply[g, Sqrt[Add[Multiply[2, c, d], Multiply[-1, e, q]]], Sqrt[Add[Multiply[2, a, c, Power[q, -1]], Multiply[c, x]]], Sqrt[Add[a, Multiply[c, Power[x, 2]]]]], -1], EllipticPi[Multiply[e, Add[Multiply[2, c, f], Multiply[-1, g, q]], Power[Multiply[g, Add[Multiply[2, c, d], Multiply[-1, e, q]]], -1]], Asin[Multiply[Sqrt[Add[Multiply[2, c, d], Multiply[-1, e, q]]], Sqrt[Add[f, Multiply[g, x]]], Power[Multiply[Sqrt[Add[Multiply[2, c, f], Multiply[-1, g, q]]], Sqrt[Add[d, Multiply[e, x]]]], -1]]], Multiply[Add[Multiply[q, d], Multiply[-1, 2, a, e]], Add[Multiply[2, c, f], Multiply[-1, g, q]], Power[Multiply[Add[Multiply[q, f], Multiply[-1, 2, a, g]], Add[Multiply[2, c, d], Multiply[-1, e, q]]], -1]]]]]
```
