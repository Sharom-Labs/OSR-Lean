# Chapter04.Section04_01_07.ProofsRule044AndVersion4_16Rule018OfBinomialInSinByRewriting: 4.1.7 (d trig)^m (a+b (c sin)^n)^p

File: `OSR/Rubi/Chapter04/Section04_01_07/ProofsRule044AndVersion4_16Rule018OfBinomialInSinByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.7 #44 `rubi04_01_07Rule044OneOverBinomialInSinRewriting` (medium)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_07Rule044OneOverBinomialInSinRewriting_holds_complex_integer_exponents`, `rubi04_01_07Rule044OneOverBinomialInSinRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.7 #22, `OSR.Rubi.rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_07.ProofsRules006To043OfPowerOfQuadraticBinomialInSinBySubstitution` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], n_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x], IntegerQ[Multiply[n, Power[2, -1]]]}
result:     Module[{k}, Star[Multiply[2, Power[Multiply[a, n], -1]], Sum[Int[Multiply[1, Power[Add[1, Multiply[-1, Power[Sin[Add[e, Multiply[f, x]]], 2], Power[Multiply[Power[-1, Multiply[4, k, Power[n, -1]]], Rt[Multiply[-1, a, Power[b, -1]], Multiply[n, Power[2, -1]]]], -1]]], -1]], x], {k, 1, Multiply[n, Power[2, -1]]}]]]
```

### 4.1.7 #18 `rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting` (medium)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting_holds_complex_integer_exponents`, `rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.7 #22, `OSR.Rubi.rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_07.ProofsRules006To043OfPowerOfQuadraticBinomialInSinBySubstitution` (similarity 0.69).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], n_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x], IntegerQ[Multiply[n, Power[2, -1]]]}
result:     Module[{k}, Dist[Multiply[2, Power[Multiply[a, n], -1]], Sum[Int[Multiply[1, Power[Add[1, Multiply[-1, Power[Sin[Add[e, Multiply[f, x]]], 2], Power[Multiply[Power[-1, Multiply[4, k, Power[n, -1]]], Rt[Multiply[-1, a, Power[b, -1]], Multiply[n, Power[2, -1]]]], -1]]], -1]], x], {k, 1, Multiply[n, Power[2, -1]]}], x]]
```
