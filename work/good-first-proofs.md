# Good first proofs

Easy rules over ℝ in unclaimed units, each with a close proved rule to copy from. Claim the unit (the whole file) first; at most two picks per unit.

## [Chapter01.Section01_01_03_02.ProofsRules041To050OfXPowerAndBinomialByExpansion](units/Chapter01.Section01_01_03_02.ProofsRules041To050OfXPowerAndBinomialByExpansion.md)

### 1.1.3.2 #2 `rubi01_01_03_02Rule002XPowerOverBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_02Rule002XPowerOverBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_02Rule002XPowerOverBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.1.3.2 #3, `OSR.Rubi.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules001To025OfXPower` (similarity 0.81).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, m, n}, x], EqQ[m, Add[n, Multiply[-1, 1]]]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Power[x, n]]], x]], Power[Multiply[b, n], -1]]
```

## [Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting](units/Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting.md)

### 1.1.1.1 #3 `rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.1.1 #7, `OSR.Rubi.rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, x]], x]], Power[b, -1]]
```

## [Chapter01.Section01_01_02_02.ProofsRule015XPowerOverQuadraticBinomialUnevaluated](units/Chapter01.Section01_01_02_02.ProofsRule015XPowerOverQuadraticBinomialUnevaluated.md)

### 1.1.2.2 #1 `rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.2.2 #2, `OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules002To024OfXPowerByReduction` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Add[a_, Multiply[b., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Power[x, 2]]], x]], Power[Multiply[2, b], -1]]
```

## [Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting](units/Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting.md)

### 1.1.1.1 #22 `rubi01_01_01_01Rule022OneOverLinearClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_01Rule022OneOverLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_01Rule022OneOverLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.1.1 #7, `OSR.Rubi.rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[c., Power[Add[a., Multiply[b., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x]}
result:     Multiply[c, Log[RemoveContent[Add[a, Multiply[b, x]], x]], Power[b, -1]]
```

## [Chapter01.Section01_01_01_02.ProofsRules001To029OfTwoLinearPowers](units/Chapter01.Section01_01_01_02.ProofsRules001To029OfTwoLinearPowers.md)

### 1.1.1.2 #9 `rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.2 #21, `OSR.Rubi.rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsVersion4_16Rules010To023OfTwoLinearPowers` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_]]], Sqrt[Add[c_, Multiply[d., x_]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], GtQ[a, 0], GtQ[Multiply[d, Power[b, -1]], 0]}
result:     Multiply[Acosh[Multiply[b, x, Power[a, -1]]], Power[Multiply[b, Sqrt[Multiply[d, Power[b, -1]]]], -1]]
```

## [Chapter01.Section01_02_01_01.ProofsRule012AndUnreleasedRule015AndVersion4_16Rule004OfQuadraticPowerByRewriting](units/Chapter01.Section01_02_01_01.ProofsRule012AndUnreleasedRule015AndVersion4_16Rule004OfQuadraticPowerByRewriting.md)

### 1.2.1.1 #8 `rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm_holds_real_integer_exponents`, `rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{b, c}, x]}
result:     Add[Multiply[Log[x], Power[b, -1]], Multiply[-1, Log[RemoveContent[Add[b, Multiply[c, x]], x]], Power[b, -1]]]
```

## [Chapter01.Section01_02_01_02.ProofsRules020To074AndVersion4_16Rules065To116OfLinearPowerAndQuadraticPowerByReduction](units/Chapter01.Section01_02_01_02.ProofsRules020To074AndVersion4_16Rules065To116OfLinearPowerAndQuadraticPowerByReduction.md)

### 1.2.1.2 #7 `rubi01_02_01_02Rule007LinearOverQuadraticClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Rule007LinearOverQuadraticClosedForm_holds_real_integer_exponents`, `rubi01_02_01_02Rule007LinearOverQuadraticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.1.2 #2, `OSR.Rubi.rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[d, Log[RemoveContent[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], x]], Power[b, -1]]
```

## [Chapter04.Section04_07_04.ProofsRules026To050OfTwoSinPowersAndCosPowerByReduction](units/Chapter04.Section04_07_04.ProofsRules026To050OfTwoSinPowersAndCosPowerByReduction.md)

### 4.7.4 #53 `rubi04_07_04Rule053CosPowerTimesSinClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_04Rule053CosPowerTimesSinClosedForm_holds_real_integer_exponents`, `rubi04_07_04Rule053CosPowerTimesSinClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.4 #8, `OSR.Rubi.rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_07_04.ProofsRules001To025` (similarity 0.78).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m.], sin[Add[c., Multiply[d., x_]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], Abs[Add[m, 2]]]}
result:     Multiply[-1, Add[m, 2], Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Cos[Multiply[Add[m, 1], Add[a, Multiply[b, x]]]], Power[Multiply[d, e, Add[m, 1]], -1]]
```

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

## [Chapter04.Section04_01_01_01.ProofsRules001To040](units/Chapter04.Section04_01_01_01.ProofsRules001To040.md)

### 4.1.1.1 #27 `rubi04_01_01_01Rule027OneOverLinearInSinClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_01Rule027OneOverLinearInSinClosedForm_holds_real_integer_exponents`, `rubi04_01_01_01Rule027OneOverLinearInSinClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsSubstitution` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], PosQ[a]}
result:     With[{Set[q, Rt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 2]]}, Add[Multiply[x, Power[q, -1]], Multiply[2, Power[Multiply[d, q], -1], Atan[Multiply[b, Cos[Add[c, Multiply[d, x]]], Power[Add[a, q, Multiply[b, Sin[Add[c, Multiply[d, x]]]]], -1]]]]]]
```

## [Chapter04.Section04_01_01_01.ProofsRules001To040](units/Chapter04.Section04_01_01_01.ProofsRules001To040.md)

### 4.1.1.1 #28 `rubi04_01_01_01Rule028OneOverLinearInSinClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_01Rule028OneOverLinearInSinClosedForm_holds_real_integer_exponents`, `rubi04_01_01_01Rule028OneOverLinearInSinClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsSubstitution` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NegQ[a]}
result:     With[{Set[q, Rt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 2]]}, Add[Multiply[-1, x, Power[q, -1]], Multiply[-1, 2, Power[Multiply[d, q], -1], Atan[Multiply[b, Cos[Add[c, Multiply[d, x]]], Power[Add[a, Multiply[-1, q], Multiply[b, Sin[Add[c, Multiply[d, x]]]]], -1]]]]]]
```

## [Chapter01.Section01_04_01.ProofsRules006To079](units/Chapter01.Section01_04_01.ProofsRules006To079.md)

### 1.4.1 #24 `rubi01_04_01Rule024PolynomialOverPolynomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_01Rule024PolynomialOverPolynomialClosedForm_holds_real_integer_exponents`, `rubi01_04_01Rule024PolynomialOverPolynomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.4.1 #28, `OSR.Rubi.rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsPolynomialSubstitution` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Pp_, Power[Qq_, -1]], x_symbol]
conditions: {PolyQ[Pp, x], PolyQ[Qq, x]}
result:     With[{Set[p, Expon[Pp, x]], Set[q, Expon[Qq, x]]}, Condition[Multiply[Coeff[Pp, x, p], Log[RemoveContent[Qq, x]], Power[Multiply[q, Coeff[Qq, x, q]], -1]], And[EqQ[p, Add[q, Multiply[-1, 1]]], EqQ[Pp, Simplify[Multiply[Coeff[Pp, x, p], Power[Multiply[q, Coeff[Qq, x, q]], -1], D[Qq, x]]]]]]]
```

## [Chapter04.Section04_07_05.ProofsRules061To085ByRewriting](units/Chapter04.Section04_07_05.ProofsRules061To085ByRewriting.md)

### 4.7.5 #80 `rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting_holds_real_integer_exponents`, `rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.5 #80, `OSR.Rubi.rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_07_05.ProofsOffCutFactors` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Power[v_, m_], p_]], x_symbol]
conditions: {FreeQ[{m, p}, x], Not[IntegerQ[p]], Not[InertTrigFreeQ[v]]}
result:     With[{Set[uu, ActivateTrig[u]], Set[vv, ActivateTrig[v]]}, Star[Multiply[Power[Power[vv, m], FracPart[p]], Power[Power[vv, Multiply[m, FracPart[p]]], -1]], Int[Multiply[uu, Power[vv, Multiply[m, p]]], x]]]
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

## [Chapter01.Section01_01_03_01.ProofsRules001To029](units/Chapter01.Section01_01_03_01.ProofsRules001To029.md)

### 1.1.3.1 #31 `rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.1 #29, `OSR.Rubi.rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules005To029ByExpansion` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[1, Power[3, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Add[Multiply[Atan[Multiply[Add[1, Multiply[2, Rt[b, 3], x, Power[Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Sqrt[3], Rt[b, 3]], -1]], Multiply[-1, Log[Add[Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]], Multiply[-1, Rt[b, 3], x]]], Power[Multiply[2, Rt[b, 3]], -1]]]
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

## [Chapter01.Section01_01_03_07.ProofsRules002To048OfPolynomialByRewriting](units/Chapter01.Section01_01_03_07.ProofsRules002To048OfPolynomialByRewriting.md)

### 1.1.3.7 #8 `rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real_integer_exponents`, `rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.3.7 #14, `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficients` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[P4_, Power[Power[Add[a_, Multiply[b., Power[x_, 4]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PolyQ[P4, x, 4], EqQ[Coeff[P4, x, 2], 0]}
result:     With[{Set[d, Coeff[P4, x, 0]], Set[e, Coeff[P4, x, 1]], Set[f, Coeff[P4, x, 3]], Set[g, Coeff[P4, x, 4]]}, Condition[Multiply[-1, Add[Multiply[a, f], Multiply[2, a, g, x], Multiply[-1, b, e, Power[x, 2]]], Power[Multiply[2, a, b, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]], EqQ[Add[Multiply[b, d], Multiply[a, g]], 0]]]
```

## [Chapter04.Section04_01_00_01.ProofsRules002To028OfSinPowerByReduction](units/Chapter04.Section04_01_00_01.ProofsRules002To028OfSinPowerByReduction.md)

### 4.1.0.1 #11 `rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting_holds_real_integer_exponents`, `rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.0.1 #12, `OSR.Rubi.rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_01.ProofsAbsoluteSine` (similarity 0.94).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Multiply[Sqrt[Multiply[a., sin[Add[e., Multiply[f., x_]]]]], Sqrt[Multiply[b., cos[Add[e., Multiply[f., x_]]]]]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x]}
result:     Star[Multiply[Sqrt[Multiply[a, Sin[Add[e, Multiply[f, x]]]]], Sqrt[Multiply[b, Cos[Add[e, Multiply[f, x]]]]], Power[Sqrt[Sin[Add[Multiply[2, e], Multiply[2, f, x]]]], -1]], Int[Sqrt[Sin[Add[Multiply[2, e], Multiply[2, f, x]]]], x]]
```

## [Chapter01.Section01_01_01_03.ProofsRules001To025](units/Chapter01.Section01_01_01_03.ProofsRules001To025.md)

### 1.1.1.3 #8 `rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.3 #33, `OSR.Rubi.rubi01_01_01_03Version4_16Rule033OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsLocallyConstantFactor` (similarity 0.76).
- Finding: nonzero: RUBI's pattern cannot match with b = 0 or d = 0 or f = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions b ≠ 0, d ≠ 0, f ≠ 0, which RUBI's rule leaves to its pattern.

```
pattern:    Int[Multiply[Add[a., Multiply[b., x_]], Sqrt[Add[c_, Multiply[d., x_]]], Power[Sqrt[Add[e_, Multiply[f., x_]]], -1]], x_]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[d, e], Multiply[c, f]], 0], GtQ[c, 0], GtQ[e, 0]}
result:     Add[Multiply[Sqrt[Multiply[c, e]], Add[Multiply[b, f, x], Multiply[-1, 2, Add[Multiply[b, e], Multiply[-1, a, f]]]], Sqrt[Add[Power[e, 2], Multiply[-1, Power[f, 2], Power[x, 2]]]], Power[Multiply[2, e, Power[f, 2]], -1]], Multiply[-1, Sqrt[Multiply[c, e]], Add[Multiply[b, e], Multiply[-1, 2, a, f]], Asin[Multiply[f, x, Power[e, -1]]], Power[Multiply[2, Power[f, 2]], -1]]]
```

## [Chapter04.Section04_03_12.ProofsRules001To010InUnevaluated](units/Chapter04.Section04_03_12.ProofsRules001To010InUnevaluated.md)

### 4.3.12 #6 `rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction_holds_real_integer_exponents`, `rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.12 #6, `OSR.Rubi.rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_12.ProofsRule006LinearTimesCotOfQuadraticReduction` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Cot[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Add[Multiply[e, Log[Sin[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], Power[Multiply[2, c], -1]], Star[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[2, c], -1]], Int[Cot[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], x]]]
```

## [Chapter01.Section01_01_03_03.ProofsRules001To027OfTwoBinomialPowers](units/Chapter01.Section01_01_03_03.ProofsRules001To027OfTwoBinomialPowers.md)

### 1.1.3.3 #37 `rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.3 #41, `OSR.Rubi.rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansion` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 4]]]], Power[Add[c_, Multiply[d., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], NegQ[Multiply[a, b]]}
result:     With[{Set[q, Rt[Multiply[-1, a, b], 4]]}, Add[Multiply[a, Power[Multiply[2, c, q], -1], Atan[Multiply[q, x, Add[a, Multiply[Power[q, 2], Power[x, 2]]], Power[Multiply[a, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]]]], Multiply[a, Power[Multiply[2, c, q], -1], Atanh[Multiply[q, x, Add[a, Multiply[-1, Power[q, 2], Power[x, 2]]], Power[Multiply[a, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]]]]]]
```

## [Chapter04.Section04_01_10.ProofsRules001To027OfLinearPowerByReduction](units/Chapter04.Section04_01_10.ProofsRules001To027OfLinearPowerByReduction.md)

### 4.1.10 #23 `rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_real_integer_exponents`, `rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.10 #32, `OSR.Rubi.rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_10.ProofsExponentialForm` (similarity 0.81).
- Finding: independence: n is not in the source FreeQ list but must be free of x for the rule to apply; the transcription declares it independent.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[n], Or[GtQ[n, 0], IGtQ[m, 0]]}
result:     Star[Power[Multiply[2, a], n], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Sin[Add[Multiply[1, Power[2, -1], Add[e, Multiply[Pi, a, Power[Multiply[2, b], -1]]]], Multiply[f, x, Power[2, -1]]]], Multiply[2, n]]], x]]
```

## [Chapter04.Section04_05_01_02.ProofsRules052To076ByReduction](units/Chapter04.Section04_05_01_02.ProofsRules052To076ByReduction.md)

### 4.5.1.2 #71 `rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting_holds_real_integer_exponents`, `rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.1.2 #63, `OSR.Rubi.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules012To069` (similarity 0.92).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Multiply[d., csc[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Multiply[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]]], -1]], Int[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], x]]
```

## [Chapter01.Section01_01_03_08.ProofsRules005To030AndVersion4_16Rule008OfPolynomialAndXPower](units/Chapter01.Section01_01_03_08.ProofsRules005To030AndVersion4_16Rule008OfPolynomialAndXPower.md)

### 1.1.3.8 #11 `rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real_integer_exponents`, `rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.3.7 #14, `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficients` (similarity 0.67).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, 2], P4_, Power[Power[Add[a_, Multiply[b., Power[x_, 4]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PolyQ[P4, x, 4], EqQ[Coeff[P4, x, 2], 0], EqQ[Coeff[P4, x, 3], 0]}
result:     With[{Set[e, Coeff[P4, x, 0]], Set[f, Coeff[P4, x, 1]], Set[h, Coeff[P4, x, 4]]}, Condition[Multiply[-1, Add[f, Multiply[-1, 2, h, Power[x, 3]]], Power[Multiply[2, b, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]], EqQ[Add[Multiply[b, e], Multiply[-1, 3, a, h]], 0]]]
```

## [Chapter04.Section04_03_12.ProofsRules001To010InUnevaluated](units/Chapter04.Section04_03_12.ProofsRules001To010InUnevaluated.md)

### 4.3.12 #5 `rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction_holds_real_integer_exponents`, `rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.12 #6, `OSR.Rubi.rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_12.ProofsRule006LinearTimesCotOfQuadraticReduction` (similarity 0.91).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Tan[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Add[Multiply[-1, e, Log[Cos[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], Power[Multiply[2, c], -1]], Star[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[2, c], -1]], Int[Tan[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], x]]]
```

## [Chapter04.Section04_05_01_02.ProofsRules052To076ByReduction](units/Chapter04.Section04_05_01_02.ProofsRules052To076ByReduction.md)

### 4.5.1.2 #73 `rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting_holds_real_integer_exponents`, `rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.1.2 #63, `OSR.Rubi.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules012To069` (similarity 0.93).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Sqrt[Multiply[d., csc[Add[e., Multiply[f., x_]]]]], Power[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[1, Power[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```
