# Chapter01.Section01_01_02_03.ProofsRule014TwoQuadraticBinomialPowersClosedForm: 1.1.2.3 (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_03/ProofsRule014TwoQuadraticBinomialPowersClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.3 #15 `rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.2.3 #15, `OSR.Rubi.rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules014To015OfTwoQuadraticBinomialPowersInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], q_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, p, q}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[2, Add[p, q, 1]], 1], 0]}
result:     Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[c, Power[Multiply[c, Add[a, Multiply[b, Power[x, 2]]], Power[Multiply[a, Add[c, Multiply[d, Power[x, 2]]]], -1]], p], Power[Add[c, Multiply[d, Power[x, 2]]], Add[Multiply[1, Power[2, -1]], p]]], -1], Hypergeometric2F1[Multiply[1, Power[2, -1]], Multiply[-1, p], Multiply[3, Power[2, -1]], Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, 2], Power[Multiply[a, Add[c, Multiply[d, Power[x, 2]]]], -1]]]]
```
