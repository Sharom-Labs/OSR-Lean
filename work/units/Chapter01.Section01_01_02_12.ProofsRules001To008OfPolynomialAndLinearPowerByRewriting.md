# Chapter01.Section01_01_02_12.ProofsRules001To008OfPolynomialAndLinearPowerByRewriting: 1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_12/ProofsRules001To008OfPolynomialAndLinearPowerByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.12 #2 `rubi01_01_02_12Rule002LinearPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_12Rule002LinearPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm_holds_real_integer_exponents`, `rubi01_01_02_12Rule002LinearPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.2.2.8 #12, `OSR.Rubi.rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_08.ProofsRules007To021OfPolynomialAndLinearPowerByRewriting` (similarity 0.67).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], P2_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[P2, x, 2], NeQ[Add[m, Multiply[2, p], 3], 0]}
result:     With[{Set[f, Coeff[P2, x, 0]], Set[g, Coeff[P2, x, 1]], Set[h, Coeff[P2, x, 2]]}, Condition[Multiply[h, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, e, Add[m, Multiply[2, p], 3]], -1]], And[EqQ[Add[Multiply[2, d, h, Add[p, 1]], Multiply[-1, e, g, Add[m, Multiply[2, p], 3]]], 0], EqQ[Add[Multiply[a, h, Add[m, 1]], Multiply[-1, b, f, Add[m, Multiply[2, p], 3]]], 0]]]]
```
