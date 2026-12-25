# Chapter01.Section01_02_01_07.ProofsRules001To017OfPolynomialAndQuadraticPowerByRewriting: 1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_07/ProofsRules001To017OfPolynomialAndQuadraticPowerByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.7 #3 `rubi01_02_01_07Rule003LinearPowerTimesPolynomialTimesQuadraticPowerClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_07Rule003LinearPowerTimesPolynomialTimesQuadraticPowerClosedForm_holds_real_integer_exponents`, `rubi01_02_01_07Rule003LinearPowerTimesPolynomialTimesQuadraticPowerClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.2.2.7 #38, `OSR.Rubi.rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsPolynomialReductions` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], P2_, Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m, p}, x], PolyQ[P2, x, 2], NeQ[Add[m, Multiply[2, p], 3], 0]}
result:     With[{Set[f, Coeff[P2, x, 0]], Set[g, Coeff[P2, x, 1]], Set[h, Coeff[P2, x, 2]]}, Condition[Multiply[h, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, e, Add[m, Multiply[2, p], 3]], -1]], And[EqQ[Add[Multiply[b, e, h, Add[m, p, 2]], Multiply[2, c, d, h, Add[p, 1]], Multiply[-1, c, e, g, Add[m, Multiply[2, p], 3]]], 0], EqQ[Add[Multiply[b, d, h, Add[p, 1]], Multiply[a, e, h, Add[m, 1]], Multiply[-1, c, e, f, Add[m, Multiply[2, p], 3]]], 0]]]]
```
