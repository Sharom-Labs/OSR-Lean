# Chapter04.Section04_05_09.ProofsRule019TanPowerTimesPowerOfTrinomialInSecSubstitution: 4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p

File: `OSR/Rubi/Chapter04/Section04_05_09/ProofsRule019TanPowerTimesPowerOfTrinomialInSecSubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.9 #20 `rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitution_holds_real_integer_exponents`, `rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, n2, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.9 #10, `OSR.Rubi.rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_05_09.ProofsRules009To010BySubstitution` (similarity 0.95).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[cot[Add[d., Multiply[e., x_]]], m.], Power[Add[a_, Multiply[b., Power[csc[Add[d., Multiply[e., x_]]], n_]], Multiply[c., Power[sec[Add[d., Multiply[e., x_]]], n2.]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[n2, Multiply[2, n]], IntegerQ[Multiply[m, Power[2, -1]]], IntegerQ[Multiply[n, Power[2, -1]]]}
result:     Module[{Set[f, FreeFactors[Cot[Add[d, Multiply[e, x]]], x]]}, Star[Multiply[-1, Power[f, Add[m, 1]], Power[e, -1]], Subst[Int[Multiply[Power[x, m], Power[ExpandToSum[Add[a, Multiply[b, Power[Add[1, Multiply[Power[f, 2], Power[x, 2]]], Multiply[n, Power[2, -1]]]], Multiply[c, Power[Add[1, Multiply[Power[f, 2], Power[x, 2]]], n]]], x], p], Power[Add[1, Multiply[Power[f, 2], Power[x, 2]]], -1]], x], x, Multiply[Cot[Add[d, Multiply[e, x]]], Power[f, -1]]]]]
```
