# Chapter01.Section01_02_01_02.ProofsRules068To079OfSqrtQuadraticByRewriting: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsRules068To079OfSqrtQuadraticByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.2 #76 `rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting_holds_complex_integer_exponents`, `rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #76, `OSR.Rubi.rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules068To079OfSqrtQuadraticByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Sqrt[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{b, c, d, e}, x], NeQ[Add[Multiply[c, d], Multiply[-1, b, e]], 0], EqQ[Power[m, 2], Multiply[1, Power[4, -1]]], LtQ[c, 0], RationalQ[b]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Multiply[Sqrt[Multiply[b, x]], Sqrt[Add[1, Multiply[c, Power[b, -1], x]]]], -1]], x]
```
