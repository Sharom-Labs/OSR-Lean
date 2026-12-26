# Good first proofs

Easy rules over ℝ in unclaimed units, each with a close proved rule to copy from. Claim the unit (the whole file) first; at most two picks per unit.

## [Chapter04.Section04_05_02_02.ProofsRules001To025OfCsc](units/Chapter04.Section04_05_02_02.ProofsRules001To025OfCsc.md)

### 4.5.2.2 #4 `rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm_holds_real_integer_exponents`, `rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Closest proved rule: 4.5.2.2 #1, `OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules001To025OfCsc` (similarity 0.91).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m.], Sqrt[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[m, Multiply[-1, Power[2, -1]]]}
result:     Multiply[2, a, c, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[b, f, Add[Multiply[2, m], 1], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]]
```

## [Chapter04.Section04_05_02_02.ProofsRules001To025OfCsc](units/Chapter04.Section04_05_02_02.ProofsRules001To025OfCsc.md)

### 4.5.2.2 #3 `rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_real_integer_exponents`, `rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.5.2.2 #16, `OSR.Rubi.rubi04_05_02_02Rule016SqrtCscTimesSqrtOfLinearInCscOverLinearInCscSubstitutionWhereRadicandNonzero_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsSubstitution` (similarity 0.82).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Sqrt[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Multiply[a, c, Log[Add[1, Multiply[b, Power[a, -1], Csc[Add[e, Multiply[f, x]]]]]], Cot[Add[e, Multiply[f, x]]], Power[Multiply[b, f, Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]]
```

## [Chapter01.Section01_04_03.ProofsRules029To053ByExpansion](units/Chapter01.Section01_04_03.ProofsRules029To053ByExpansion.md)

### 1.4.3 #29 `rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.4.3 #48, `OSR.Rubi.rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 0.82).
- Finding: Same pattern, guards and result as integration.rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.

```
pattern:    Int[Sqrt[Add[a_, Multiply[b., Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2], c]], 0]}
result:     Add[Multiply[2, Power[b, 2], d, Power[x, 3], Power[Multiply[3, Power[Add[a, Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]], Multiply[3, Power[2, -1]]]], -1]], Multiply[2, a, x, Power[Sqrt[Add[a, Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]], -1]]]
```

## [Chapter01.Section01_01_04_03.ProofsRules001To007OfXPowerAndPowerOfXPowerSumByReduction](units/Chapter01.Section01_01_04_03.ProofsRules001To007OfXPowerAndPowerOfXPowerSumByReduction.md)

### 1.1.4.3 #3 `rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (j, jn, m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.3.3 #8, `OSR.Rubi.rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsReductions` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, jn.]]], p_], Add[c_, Multiply[d., Power[x_, n.]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, j, m, n, p}, x], EqQ[jn, Add[j, n]], Not[IntegerQ[p]], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[a, d, Add[m, Multiply[j, p], 1]], Multiply[-1, b, c, Add[m, n, Multiply[p, Add[j, n]], 1]]], 0], Or[GtQ[e, 0], IntegersQ[j]], NeQ[Add[m, Multiply[j, p], 1], 0]}
result:     Multiply[c, Power[e, Add[j, Multiply[-1, 1]]], Power[Multiply[e, x], Add[m, Multiply[-1, j], 1]], Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, Add[j, n]]]], Add[p, 1]], Power[Multiply[a, Add[m, Multiply[j, p], 1]], -1]]
```

## [Chapter01.Section01_04_01.ProofsRules023To061BySubstitution](units/Chapter01.Section01_04_01.ProofsRules023To061BySubstitution.md)

### 1.4.1 #40 `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_holds_real_integer_exponents`, `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.1 #39, `OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsRules006To078WithFunctionsInPlaceOfConstants` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[a., v_], m_], Power[Multiply[b., v_], n_], Fx.], x_symbol]
conditions: {FreeQ[{a, b, m, n}, x], Not[IntegerQ[m]], Not[IntegerQ[n]], Not[IntegerQ[Add[m, n]]]}
result:     Star[Multiply[Power[b, IntPart[n]], Power[Multiply[b, v], FracPart[n]], Power[Multiply[Power[a, IntPart[n]], Power[Multiply[a, v], FracPart[n]]], -1]], Int[Multiply[Power[Multiply[a, v], Add[m, n]], Fx], x]]
```
