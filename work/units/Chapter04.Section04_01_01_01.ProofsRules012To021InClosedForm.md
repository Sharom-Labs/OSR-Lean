# Chapter04.Section04_01_01_01.ProofsRules012To021InClosedForm: 4.1.1.1 (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_01_01/ProofsRules012To021InClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.1.1 #12 `rubi04_01_01_01Rule012SinPowerClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_01Rule012SinPowerClosedForm_holds_complex_integer_exponents`, `rubi04_01_01_01Rule012SinPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 4.1.1.1 #12, `OSR.Rubi.rubi04_01_01_01Rule012SinPowerClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules012To021InClosedForm` (similarity 1.0).
- Finding: excluded points: stated where cos(c + d x) ≠ 0; the rule claims nothing at the other points, and a proof also shows that they are isolated.

```
pattern:    Int[Power[Multiply[b., sin[Add[c., Multiply[d., x_]]]], n_], x_symbol]
conditions: {FreeQ[{b, c, d, n}, x], Not[IntegerQ[Multiply[2, n]]]}
result:     Multiply[Cos[Add[c, Multiply[d, x]]], Power[Multiply[b, Sin[Add[c, Multiply[d, x]]]], Add[n, 1]], Power[Multiply[b, d, Add[n, 1], Sqrt[Power[Cos[Add[c, Multiply[d, x]]], 2]]], -1], Hypergeometric2F1[Multiply[1, Power[2, -1]], Multiply[Add[n, 1], Power[2, -1]], Multiply[Add[n, 3], Power[2, -1]], Power[Sin[Add[c, Multiply[d, x]]], 2]]]
```
