# Chapter01.Section01_01_03_02.ProofsRules019To080OfXPowerByReduction: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsRules019To080OfXPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.2 #66 `rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution_holds_complex_integer_exponents`, `rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.2 #66, `OSR.Rubi.rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules019To080OfXPowerByReduction` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
conditions: {FreeQ[{a1, b1, a2, b2, c, p}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], IGtQ[Multiply[2, n], 0], FractionQ[m], IntBinomialQ[Multiply[a1, a2], Multiply[b1, b2], c, Multiply[2, n], m, p, x]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[k, Power[c, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1]], Multiply[-1, 1]]], Power[Add[a1, Multiply[b1, Power[x, Multiply[k, n]], Power[Power[c, n], -1]]], p], Power[Add[a2, Multiply[b2, Power[x, Multiply[k, n]], Power[Power[c, n], -1]]], p]], x], x, Power[Multiply[c, x], Multiply[1, Power[k, -1]]]]]]
```
