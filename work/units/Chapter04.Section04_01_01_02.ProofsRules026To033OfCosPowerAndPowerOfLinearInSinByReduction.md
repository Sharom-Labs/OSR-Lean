# Chapter04.Section04_01_01_02.ProofsRules026To033OfCosPowerAndPowerOfLinearInSinByReduction: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsRules026To033OfCosPowerAndPowerOfLinearInSinByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 4.1.1.2 #31 `rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitution_holds_real_integer_exponents`, `rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.1.2 #18, `OSR.Rubi.rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsHalfAngleFactors` (similarity 0.9).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g., cos[Add[e., Multiply[f., x_]]]]], Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f, g}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[2, Sqrt[2], Sqrt[Multiply[g, Cos[Add[e, Multiply[f, x]]]]], Sqrt[Multiply[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Add[a, Multiply[-1, b]], Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]]], -1]]], Power[Multiply[f, g, Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Multiply[Add[1, Cos[Add[e, Multiply[f, x]]], Sin[Add[e, Multiply[f, x]]]], Power[Add[1, Cos[Add[e, Multiply[f, x]]], Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], -1]]]], -1]], Subst[Int[Multiply[1, Power[Sqrt[Add[1, Multiply[Add[a, b], Power[x, 4], Power[Add[a, Multiply[-1, b]], -1]]]], -1]], x], x, Sqrt[Multiply[Add[1, Cos[Add[e, Multiply[f, x]]], Sin[Add[e, Multiply[f, x]]]], Power[Add[1, Cos[Add[e, Multiply[f, x]]], Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], -1]]]]]
```

### 4.1.1.2 #35 `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution_holds_real_integer_exponents`, `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 3 residual integral(s).
- Closest proved rule: 4.1.1.2 #34, `OSR.Rubi.rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsReductionFormulas` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Multiply[g., cos[Add[e., Multiply[f., x_]]]]], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f, g}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     With[{Set[q, Rt[Add[Multiply[-1, Power[a, 2]], Power[b, 2]], 2]]}, Add[Star[Multiply[a, g, Power[Multiply[2, b], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g, Cos[Add[e, Multiply[f, x]]]]], Add[q, Multiply[b, Cos[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[a, g, Power[Multiply[2, b], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g, Cos[Add[e, Multiply[f, x]]]]], Add[q, Multiply[-1, b, Cos[Add[e, Multiply[f, x]]]]]], -1]], x]]], Star[Multiply[b, g, Power[f, -1]], Subst[Int[Multiply[Sqrt[x], Power[Add[Multiply[Power[g, 2], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], Multiply[Power[b, 2], Power[x, 2]]], -1]], x], x, Multiply[g, Cos[Add[e, Multiply[f, x]]]]]]]]
```

### 4.1.1.2 #36 `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution_holds_real_integer_exponents`, `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 3 residual integral(s).
- Closest proved rule: 4.1.1.2 #34, `OSR.Rubi.rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsReductionFormulas` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g., cos[Add[e., Multiply[f., x_]]]]], Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f, g}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     With[{Set[q, Rt[Add[Multiply[-1, Power[a, 2]], Power[b, 2]], 2]]}, Add[Star[Multiply[-1, a, Power[Multiply[2, q], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g, Cos[Add[e, Multiply[f, x]]]]], Add[q, Multiply[b, Cos[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[a, Power[Multiply[2, q], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g, Cos[Add[e, Multiply[f, x]]]]], Add[q, Multiply[-1, b, Cos[Add[e, Multiply[f, x]]]]]], -1]], x]]], Star[Multiply[b, g, Power[f, -1]], Subst[Int[Multiply[1, Power[Multiply[Sqrt[x], Add[Multiply[Power[g, 2], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], Multiply[Power[b, 2], Power[x, 2]]]], -1]], x], x, Multiply[g, Cos[Add[e, Multiply[f, x]]]]]]]]
```
