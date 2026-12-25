# Chapter01.Section01_02_02_02.ProofsRules001To025AndVersion4_16Rules008To014OfXPowerByReduction: 1.2.2.2 (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_02/ProofsRules001To025AndVersion4_16Rules008To014OfXPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.2 #1 `rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.2 #1, `OSR.Rubi.rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules001To025AndVersion4_16Rules008To014OfXPowerByReduction` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
conditions: {FreeQ[{b, c, d, m}, x], IntegerQ[p]}
result:     Star[Multiply[1, Power[Power[d, Multiply[2, p]], -1]], Int[Multiply[Power[Multiply[d, x], Add[m, Multiply[2, p]]], Power[Add[b, Multiply[c, Power[x, 2]]], p]], x]]
```
