# Chapter01.Section01_01_02_08.ProofsLocallyConstantFactor: 1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_08/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.8 #86 `rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_holds_real_integer_exponents`, `rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.8 #86, `OSR.Rubi.rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where (-1) a + (-1) b x^2 is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[x_, Power[Multiply[Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[4, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, Power[c, 2]], Multiply[2, a, Power[d, 2]]], 0], PosQ[a]}
result:     Star[Multiply[Power[Add[Multiply[-1, a], Multiply[-1, b, Power[x, 2]]], Multiply[3, Power[4, -1]]], Power[Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[3, Power[4, -1]]], -1]], Int[Multiply[x, Power[Multiply[Add[c, Multiply[d, x]], Power[Add[Multiply[-1, a], Multiply[-1, b, Power[x, 2]]], Multiply[3, Power[4, -1]]]], -1]], x]]
```
