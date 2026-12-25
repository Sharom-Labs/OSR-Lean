# Chapter01.Section01_02_02_01.ProofsRule043QuarticTrinomialPowerRewriting: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsRule043QuarticTrinomialPowerRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.1 #43 `rubi01_02_02_01Rule043QuarticTrinomialPowerRewriting` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule043QuarticTrinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_02_01Rule043QuarticTrinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.1 #43, `OSR.Rubi.rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRootFactors` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Power[a, IntPart[p]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]], FracPart[p]], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]], FracPart[p]]], -1]], Int[Multiply[Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]], p], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]], p]], x]]]
```
