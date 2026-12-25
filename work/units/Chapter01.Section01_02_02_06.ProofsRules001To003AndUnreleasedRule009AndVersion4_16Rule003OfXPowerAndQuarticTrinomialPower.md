# Chapter01.Section01_02_02_06.ProofsRules001To003AndUnreleasedRule009AndVersion4_16Rule003OfXPowerAndQuarticTrinomialPower: 1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_06/ProofsRules001To003AndUnreleasedRule009AndVersion4_16Rule003OfXPowerAndQuarticTrinomialPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.6 #4 `rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_real_integer_exponents`, `rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.2.2.8 #12, `OSR.Rubi.rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_08.ProofsRules007To021OfPolynomialAndLinearPowerByRewriting` (similarity 0.62).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, m, p}, x], PolyQ[Pq, Power[x, 2]], EqQ[Expon[Pq, x], 4]}
result:     With[{Set[e, Coeff[Pq, x, 0]], Set[f, Coeff[Pq, x, 2]], Set[g, Coeff[Pq, x, 4]]}, Condition[Multiply[e, Power[Multiply[d, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[a, d, Add[m, 1]], -1]], And[And[EqQ[Add[Multiply[a, f, Add[m, 1]], Multiply[-1, b, e, Add[m, Multiply[2, p], 3]]], 0], EqQ[Add[Multiply[a, g, Add[m, 1]], Multiply[-1, c, e, Add[m, Multiply[4, p], 5]]], 0]], NeQ[m, -1]]]]
```
