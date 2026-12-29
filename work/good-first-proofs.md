# Good first proofs

Easy proofs and condition reviews in unclaimed units, each with a close example. Claim the unit (the whole file) first; at most two picks per unit.

## [Chapter01.Section01_02_03_04.ProofsSymbolicExponents](units/Chapter01.Section01_02_03_04.ProofsSymbolicExponents.md)

### 1.2.3.4 #24 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, Multiply[n, Power[k, -1]]]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

## [Chapter04.Section04_01_02_02.ProofsReductionFormulas](units/Chapter04.Section04_01_02_02.ProofsReductionFormulas.md)

### 4.1.2.2 #62 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real`.
- Review: `NeQ[Add[n, 1], 0]`; `NeQ[Add[n, 2], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 4], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[IGtQ[m, 0], IntegersQ[Multiply[2, m], Multiply[2, n]]], Not[Less[m, -1]], LtQ[n, -1], Or[LtQ[n, -2], EqQ[Add[m, n, 4], 0]]}
result:     Add[Multiply[Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[a, d, f, Add[n, 1]], -1]], Multiply[-1, b, Add[m, n, 2], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Power[Multiply[Power[a, 2], Power[d, 2], f, Add[n, 1], Add[n, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[a, 2], Power[d, 2], Add[n, 1], Add[n, 2]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Simp[Add[Multiply[Power[a, 2], n, Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 3]], Multiply[a, b, m, Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 4]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]]
```

## [Chapter01.Section01_01_02_08.ProofsReductions](units/Chapter01.Section01_01_02_08.ProofsReductions.md)

### 1.1.2.8 #32 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #31, `OSR.Rubi.rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules031To035OfXPowerAndLinearAndQuadraticBinomialPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], GtQ[p, 0], LtQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]]}
result:     Add[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, 1], x]], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Star[Multiply[2, p, Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[a, d, Add[m, 1]], Multiply[-1, b, c, Add[m, Multiply[2, p], 2], x]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

## [Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules045To094WithPowersOfLinear](units/Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules045To094WithPowersOfLinear.md)

### 1.2.1.2 #59 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule059LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule059LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[m, Multiply[2, p], 3], 0], LtQ[p, -1], GtQ[m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[d, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Add[p, 1]], -1]], Multiply[-1, d, e, Add[m, Multiply[-1, 1]], Power[Multiply[b, Add[p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

## [Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin](units/Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin.md)

### 4.1.2.3 #2 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.3 #1, `OSR.Rubi.rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (same family).

```
pattern:    Int[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[b, Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```

## [Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction](units/Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction.md)

### 1.2.1.4 #72 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_real`.
- Review: `Or[NeQ[a, 0], NeQ[b, 0], NeQ[c, 0]]`; `NeQ[g, 0]`; `NeQ[Add[Multiply[2, m], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #76, `OSR.Rubi.rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (same family).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Power[Sqrt[Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[Multiply[2, m]], GtQ[m, 0]}
result:     Add[Multiply[2, Power[Add[d, Multiply[e, x]], m], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Power[Multiply[g, Add[Multiply[2, m], 3]], -1]], Multiply[-1, 1, Power[Multiply[g, Add[Multiply[2, m], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1], Simp[Add[Multiply[b, d, f], Multiply[2, a, Add[Multiply[e, f, m], Multiply[-1, d, g, Add[m, 1]]]], Multiply[Add[Multiply[2, c, d, f], Multiply[-1, 2, a, e, g], Multiply[b, Add[Multiply[e, f], Multiply[-1, d, g]], Add[Multiply[2, m], 1]]], x], Multiply[-1, Add[Multiply[b, e, g], Multiply[2, c, Add[Multiply[d, g, m], Multiply[-1, e, f, Add[m, 1]]]]], Power[x, 2]]], x]], x]]]
```

## [Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules035To044OfLinearPowerByReduction](units/Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules035To044OfLinearPowerByReduction.md)

### 1.2.1.2 #41 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], GtQ[m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]], Multiply[-1, Power[e, 2], Add[m, p], Power[Multiply[c, Add[p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

## [Chapter07.Section07_02_06.ProofsRules017To021BySubstitution](units/Chapter07.Section07_02_06.ProofsRules017To021BySubstitution.md)

### 7.2.6 #21 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_real`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #16, `OSR.Rubi.rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[f_, Multiply[c., Power[Acosh[Add[a., Multiply[b., x_]]], n.]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, f}, x], IGtQ[m, 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[b, -1]], Subst[Int[Multiply[Power[Add[Multiply[-1, a, Power[b, -1]], Multiply[Cosh[x], Power[b, -1]]], m], Power[f, Multiply[c, Power[x, n]]], Sinh[x]], x], x, Acosh[Add[a, Multiply[b, x]]]]]
```

## [Chapter07.Section07_02_05.ProofsRules001To020OfPowerOfLinearInArccoshAndLinearPowerBySubstitution](units/Chapter07.Section07_02_05.ProofsRules001To020OfPowerOfLinearInArccoshAndLinearPowerBySubstitution.md)

### 7.2.5 #4 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #4, `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sinh[x], Power[Add[Multiply[c, d], Multiply[e, Cosh[x]]], m]], x], x, Acosh[Multiply[c, x]]]]
```

## [Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules035To044OfLinearPowerByReduction](units/Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules035To044OfLinearPowerByReduction.md)

### 1.2.1.2 #35 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, p, 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[LtQ[m, -2], EqQ[Add[m, Multiply[2, p], 1], 0]], NeQ[Add[m, p, 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Add[m, p, 1]], -1]], Multiply[-1, c, p, Power[Multiply[Power[e, 2], Add[m, p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

## [Chapter01.Section01_02_03_04.ProofsSymbolicExponents](units/Chapter01.Section01_02_03_04.ProofsSymbolicExponents.md)

### 1.2.3.4 #24 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, Multiply[n, Power[k, -1]]]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

## [Chapter01.Section01_02_03_03.ProofsRules066To067OfBinomialByExpansion](units/Chapter01.Section01_02_03_03.ProofsRules066To067OfBinomialByExpansion.md)

### 1.2.3.3 #67 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if c = 0, and for p = 0 wherever both bases of the power p allow it.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (same family).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, m.]]], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[m, Multiply[-1, n], 1], 0]}
result:     Add[Star[A, Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]], Star[B, Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]]
```

## [Chapter04.Section04_01_02_02.ProofsReductionFormulas](units/Chapter04.Section04_01_02_02.ProofsReductionFormulas.md)

### 4.1.2.2 #60 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[m, 2], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 4], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, n}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegersQ[Multiply[2, m], Multiply[2, n]], LtQ[m, -1], Not[LtQ[n, -1]], Or[LtQ[m, -2], EqQ[Add[m, n, 4], 0]]}
result:     Add[Multiply[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[a, Power[b, 2], d, f, Add[m, 1]], -1]], Multiply[Add[Multiply[Power[a, 2], Add[n, Multiply[-1, m], 1]], Multiply[-1, Power[b, 2], Add[m, n, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[Power[a, 2], Power[b, 2], d, f, Add[m, 1], Add[m, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[a, 2], Power[b, 2], Add[m, 1], Add[m, 2]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n], Simp[Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 3]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 3]], Multiply[a, b, Add[m, 2], Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 2], Add[n, 2], Add[n, 3]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 4]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]]
```

## [Chapter07.Section07_02_02.ProofsRule004XPowerTimesPowerOfLinearInArccoshSubstitution](units/Chapter07.Section07_02_02.ProofsRule004XPowerTimesPowerOfLinearInArccoshSubstitution.md)

### 7.2.2 #4 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.2 #4, `OSR.Rubi.rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_02.ProofsRule004XPowerTimesPowerOfLinearInArcsinhSubstitution` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[m, 0], GeQ[n, -2], LtQ[n, -1]}
result:     Add[Multiply[Power[x, m], Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Star[Multiply[1, Power[Multiply[Power[b, 2], Power[c, Add[m, 1]], Add[n, 1]], -1]], Subst[Int[ExpandTrigReduce[Power[x, Add[n, 1]], Multiply[Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[m, Multiply[-1, 1]]], Add[m, Multiply[-1, Add[m, 1], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], 2]]]], x], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]]
```

## [Chapter01.Section01_02_02_07.ProofsReductions](units/Chapter01.Section01_02_02_07.ProofsReductions.md)

### 1.2.2.7 #12 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #18, `OSR.Rubi.rubi01_02_02_07Rule018QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], NeQ[Add[Multiply[B, d], Multiply[A, e]], 0]}
result:     Add[Multiply[Add[Multiply[B, d], Multiply[A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[-1, Add[Multiply[B, d], Multiply[-1, A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[Add[d, Multiply[-1, e, Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]
```

## [Chapter07.Section07_02_05.ProofsRules001To020OfPowerOfLinearInArccoshAndLinearPowerBySubstitution](units/Chapter07.Section07_02_05.ProofsRules001To020OfPowerOfLinearInArccoshAndLinearPowerBySubstitution.md)

### 7.2.5 #1 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[n, 0]}
result:     Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sinh[x], Power[Add[Multiply[c, d], Multiply[e, Cosh[x]]], -1]], x], x, Acosh[Multiply[c, x]]]
```

## [Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules045To094WithPowersOfLinear](units/Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules045To094WithPowersOfLinear.md)

### 1.2.1.2 #45 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule045LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule045LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, p, 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[m, 0], NeQ[Add[m, p, 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[-1, e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1]], Multiply[c, Add[m, Multiply[2, p], 2], Power[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

## [Chapter01.Section01_02_01_03Version4_16.ProofsReductions](units/Chapter01.Section01_02_01_03Version4_16.ProofsReductions.md)

### 1.2.1.3 #52 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #56, `OSR.Rubi.rubi01_02_01_03Version4_16Rule056LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules048To056OfLinearPowerAndLinear` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[Or[IntegerQ[p], Not[RationalQ[m]]], And[GeQ[m, -1], LtQ[m, 0]]], Not[ILtQ[Add[m, Multiply[2, p]], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[c, e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, g, Add[Multiply[c, d], Multiply[2, c, d, p], Multiply[-1, b, e, p]]], Multiply[g, c, e, Add[m, Multiply[2, p], 1], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[-1, p, Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[c, e, f, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Add[m, Multiply[2, p], 2]], Multiply[g, Add[Multiply[a, e, Add[Multiply[b, e], Multiply[-1, 2, c, d, m], Multiply[b, e, m]]], Multiply[b, d, Add[Multiply[b, e, p], Multiply[-1, c, d], Multiply[-1, 2, c, d, p]]]]], Multiply[Add[Multiply[c, e, f, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[m, Multiply[2, p], 2]], Multiply[g, Add[Multiply[Power[b, 2], Power[e, 2], Add[p, m, 1]], Multiply[-1, 2, Power[c, 2], Power[d, 2], Add[1, Multiply[2, p]]], Multiply[-1, c, e, Add[Multiply[b, d, Add[m, Multiply[-1, 2, p]]], Multiply[2, a, e, Add[m, Multiply[2, p], 1]]]]]]], x]], x]], x]]]
```

## [Chapter01.Section01_01_02_08.ProofsReductions](units/Chapter01.Section01_01_02_08.ProofsReductions.md)

### 1.1.2.8 #32 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #31, `OSR.Rubi.rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules031To035OfXPowerAndLinearAndQuadraticBinomialPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], GtQ[p, 0], LtQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]]}
result:     Add[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, 1], x]], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Star[Multiply[2, p, Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[a, d, Add[m, 1]], Multiply[-1, b, c, Add[m, Multiply[2, p], 2], x]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

## [Chapter01.Section01_02_02_07.ProofsReductions](units/Chapter01.Section01_02_02_07.ProofsReductions.md)

### 1.2.2.7 #11 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #17, `OSR.Rubi.rubi01_02_02_07Rule017QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], NeQ[Add[Multiply[B, d], Multiply[A, e]], 0]}
result:     Add[Multiply[Add[Multiply[B, d], Multiply[A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[-1, Add[Multiply[B, d], Multiply[-1, A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[Add[d, Multiply[-1, e, Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]]
```

## [Chapter04.Section04_01_01_02.ProofsRules014To016OfCosPowerByReduction](units/Chapter04.Section04_01_01_02.ProofsRules014To016OfCosPowerByReduction.md)

### 4.1.1.2 #14 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[Add[Add[Multiply[2, m], p], 1], 0]`; `EqQ[Multiply[Add[p, -1], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (same family).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LeQ[m, -2], GtQ[p, 1], NeQ[Add[Multiply[2, m], p, 1], 0], Not[ILtQ[Add[m, p, 1], 0]], IntegersQ[Multiply[2, m], Multiply[2, p]]}
result:     Add[Multiply[2, g, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[b, f, Add[Multiply[2, m], p, 1]], -1]], Star[Multiply[Power[g, 2], Add[p, Multiply[-1, 1]], Power[Multiply[Power[b, 2], Add[Multiply[2, m], p, 1]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]]], x]]]
```

## [Chapter04.Section04_01_04_02.ProofsRules015To016OfTwoPowersOfLinearInSinByReduction](units/Chapter04.Section04_01_04_02.ProofsRules015To016OfTwoPowersOfLinearInSinByReduction.md)

### 4.1.4.2 #15 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `EqQ[Multiply[Multiply[m, Add[Add[Multiply[Power[c, 2], C], Multiply[Multiply[Multiply[-1, B], c], d]], Multiply[A, Power[d, 2]]]], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.2 #17, `OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules017To018OfTwoPowersOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]], Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, C, m}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], Not[LtQ[m, Multiply[-1, Power[2, -1]]]], Or[LtQ[n, -1], EqQ[Add[m, n, 2], 0]]}
result:     Add[Multiply[-1, Add[Multiply[Power[c, 2], C], Multiply[-1, B, c, d], Multiply[A, Power[d, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Power[Multiply[d, f, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Star[Multiply[1, Power[Multiply[b, d, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Simp[Add[Multiply[A, d, Add[Multiply[a, d, m], Multiply[b, c, Add[n, 1]]]], Multiply[Add[Multiply[c, C], Multiply[-1, B, d]], Add[Multiply[a, c, m], Multiply[b, d, Add[n, 1]]]], Multiply[b, Add[Multiply[d, Add[Multiply[B, c], Multiply[-1, A, d]], Add[m, n, 2]], Multiply[-1, C, Add[Multiply[Power[c, 2], Add[m, 1]], Multiply[Power[d, 2], Add[n, 1]]]]], Sin[Add[e, Multiply[f, x]]]]], x]], x]]]
```

## [Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin](units/Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin.md)

### 4.1.2.3 #2 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.3 #1, `OSR.Rubi.rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (same family).

```
pattern:    Int[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[b, Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```

## [Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction](units/Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction.md)

### 1.2.1.4 #72 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex`.
- Review: `Or[NeQ[a, 0], NeQ[b, 0], NeQ[c, 0]]`; `NeQ[g, 0]`; `NeQ[Add[Multiply[2, m], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #76, `OSR.Rubi.rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (same family).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Power[Sqrt[Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[Multiply[2, m]], GtQ[m, 0]}
result:     Add[Multiply[2, Power[Add[d, Multiply[e, x]], m], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Power[Multiply[g, Add[Multiply[2, m], 3]], -1]], Multiply[-1, 1, Power[Multiply[g, Add[Multiply[2, m], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1], Simp[Add[Multiply[b, d, f], Multiply[2, a, Add[Multiply[e, f, m], Multiply[-1, d, g, Add[m, 1]]]], Multiply[Add[Multiply[2, c, d, f], Multiply[-1, 2, a, e, g], Multiply[b, Add[Multiply[e, f], Multiply[-1, d, g]], Add[Multiply[2, m], 1]]], x], Multiply[-1, Add[Multiply[b, e, g], Multiply[2, c, Add[Multiply[d, g, m], Multiply[-1, e, f, Add[m, 1]]]]], Power[x, 2]]], x]], x]]]
```

## [Chapter01.Section01_02_01_03Version4_16.ProofsReductions](units/Chapter01.Section01_02_01_03Version4_16.ProofsReductions.md)

### 1.2.1.3 #51 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[m, -1]`; `NeQ[e, 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, m}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], RationalQ[p], Greater[p, 0], Or[Or[LtQ[m, -1], EqQ[p, 1]], And[IntegerQ[p], Not[RationalQ[m]]]], NeQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, d, g, Add[Multiply[2, p], 1]], Multiply[e, g, Add[m, 1], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[p, Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[g, Add[Multiply[2, a, e], Multiply[2, a, e, m]]], Multiply[Add[Multiply[g, Add[Multiply[2, c, d], Multiply[4, c, d, p]]], Multiply[-1, 2, c, e, f, Add[m, Multiply[2, p], 2]]], x]], x]], x]]]
```

## [Chapter07.Section07_02_06.ProofsRules017To021BySubstitution](units/Chapter07.Section07_02_06.ProofsRules017To021BySubstitution.md)

### 7.2.6 #21 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #16, `OSR.Rubi.rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[f_, Multiply[c., Power[Acosh[Add[a., Multiply[b., x_]]], n.]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, f}, x], IGtQ[m, 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[b, -1]], Subst[Int[Multiply[Power[Add[Multiply[-1, a, Power[b, -1]], Multiply[Cosh[x], Power[b, -1]]], m], Power[f, Multiply[c, Power[x, n]]], Sinh[x]], x], x, Acosh[Add[a, Multiply[b, x]]]]]
```

## [Chapter07.Section07_03_06.ProofsRules010To077OfBinomialPowerByRewriting](units/Chapter07.Section07_03_06.ProofsRules010To077OfBinomialPowerByRewriting.md)

### 7.3.6 #37 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], GtQ[c, 0]}
result:     Star[Power[c, p], Int[Multiply[u, Power[Add[1, Multiply[-1, 1, Power[Multiply[a, x], -1]]], p], Power[Add[1, Multiply[1, Power[Multiply[a, x], -1]]], p], Power[E, Multiply[n, Atanh[Multiply[a, x]]]]], x]]
```

## [Chapter01.Section01_01_01_02.ProofsRootSubstitutions](units/Chapter01.Section01_01_01_02.ProofsRootSubstitutions.md)

### 1.1.1.2 #10 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `GtQ[c, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.1.2 #11, `OSR.Rubi.rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsSubstitutions` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_]]], Sqrt[Add[c_, Multiply[d., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], GtQ[c, 0]}
result:     Star[Multiply[2, Power[Multiply[b, Sqrt[c]], -1]], Subst[Int[Multiply[1, Power[Sqrt[Add[2, Multiply[-1, Power[x, 2], Power[a, -1]]]], -1]], x], x, Sqrt[Add[a, Multiply[b, x]]]]]
```

## [Chapter01.Section01_02_03_03.ProofsRules066To067OfBinomialByExpansion](units/Chapter01.Section01_02_03_03.ProofsRules066To067OfBinomialByExpansion.md)

### 1.2.3.3 #67 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if c = 0, and for p = 0 wherever both bases of the power p allow it.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (same family).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, m.]]], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[m, Multiply[-1, n], 1], 0]}
result:     Add[Star[A, Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]], Star[B, Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]]
```

## [Chapter07.Section07_03_06.ProofsRules010To077OfBinomialPowerByRewriting](units/Chapter07.Section07_03_06.ProofsRules010To077OfBinomialPowerByRewriting.md)

### 7.3.6 #10 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `IntegerQ[Multiply[n, Power[2, -1]]]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], GtQ[c, 0]}
result:     Star[Multiply[Power[-1, Multiply[n, Power[2, -1]]], Power[c, p]], Int[Multiply[u, Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], Power[Add[1, Multiply[1, Power[Multiply[a, x], -1]]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, 1, Power[Multiply[a, x], -1]]], Multiply[n, Power[2, -1]]], -1]], x]]
```

## [Chapter01.Section01_01_03_06.ProofsReciprocalRoots](units/Chapter01.Section01_01_03_06.ProofsReciprocalRoots.md)

### 1.1.3.6 #22 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[g, 0]`; `Or[IntegerQ[n], GtQ[g, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, p, q, r}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[g, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Add[c, Multiply[d, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], q], Power[Add[e, Multiply[f, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], r], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[g, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

## [Chapter01.Section01_01_03_02.ProofsWithPrincipalValuesOfQuarterPowers](units/Chapter01.Section01_01_03_02.ProofsWithPrincipalValuesOfQuarterPowers.md)

### 1.1.3.2 #41 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule041XPowerOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_real`.
- Review: `NeQ[Rt[Multiply[a, Power[b, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The samples found no failure inside the conditions.
- Closest exact range: 1.1.3.2 #43, `OSR.Rubi.rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules039To046ByExpansion` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[n, Power[4, -1]], 0], IGtQ[m, 0], LtQ[m, Add[n, Multiply[-1, 1]]], GtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], 4]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], 4]]]}, Add[Star[Multiply[Power[s, 3], Power[Multiply[2, Sqrt[2], b, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[4, -1]]]], Power[Add[Power[r, 2], Multiply[-1, Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]], Multiply[-1, Star[Multiply[Power[s, 3], Power[Multiply[2, Sqrt[2], b, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[4, -1]]]], Power[Add[Power[r, 2], Multiply[Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]]]]]
```

## [Chapter04.Section04_01_01_02.ProofsRules014To016OfCosPowerByReduction](units/Chapter04.Section04_01_01_02.ProofsRules014To016OfCosPowerByReduction.md)

### 4.1.1.2 #14 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[Add[Add[Multiply[2, m], p], 1], 0]`; `EqQ[Multiply[Add[p, -1], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (same family).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LeQ[m, -2], GtQ[p, 1], NeQ[Add[Multiply[2, m], p, 1], 0], Not[ILtQ[Add[m, p, 1], 0]], IntegersQ[Multiply[2, m], Multiply[2, p]]}
result:     Add[Multiply[2, g, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[b, f, Add[Multiply[2, m], p, 1]], -1]], Star[Multiply[Power[g, 2], Add[p, Multiply[-1, 1]], Power[Multiply[Power[b, 2], Add[Multiply[2, m], p, 1]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]]], x]]]
```

## [Chapter04.Section04_01_04_02.ProofsRules015To016OfTwoPowersOfLinearInSinByReduction](units/Chapter04.Section04_01_04_02.ProofsRules015To016OfTwoPowersOfLinearInSinByReduction.md)

### 4.1.4.2 #15 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `EqQ[Multiply[Multiply[m, Add[Add[Multiply[Power[c, 2], C], Multiply[Multiply[Multiply[-1, B], c], d]], Multiply[A, Power[d, 2]]]], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.2 #17, `OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules017To018OfTwoPowersOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]], Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, C, m}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], Not[LtQ[m, Multiply[-1, Power[2, -1]]]], Or[LtQ[n, -1], EqQ[Add[m, n, 2], 0]]}
result:     Add[Multiply[-1, Add[Multiply[Power[c, 2], C], Multiply[-1, B, c, d], Multiply[A, Power[d, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Power[Multiply[d, f, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Star[Multiply[1, Power[Multiply[b, d, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Simp[Add[Multiply[A, d, Add[Multiply[a, d, m], Multiply[b, c, Add[n, 1]]]], Multiply[Add[Multiply[c, C], Multiply[-1, B, d]], Add[Multiply[a, c, m], Multiply[b, d, Add[n, 1]]]], Multiply[b, Add[Multiply[d, Add[Multiply[B, c], Multiply[-1, A, d]], Add[m, n, 2]], Multiply[-1, C, Add[Multiply[Power[c, 2], Add[m, 1]], Multiply[Power[d, 2], Add[n, 1]]]]], Sin[Add[e, Multiply[f, x]]]]], x]], x]]]
```

## [Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation](units/Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation.md)

### 1.2.3.3 #17 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule017BinomialOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[Multiply[-1, a], Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `Defined[Rt[Multiply[Multiply[2, d], e], 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (same family).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[a_, Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], PosQ[Multiply[d, e]]}
result:     With[{Set[q, Rt[Multiply[2, d, e], 2]]}, Add[Star[Multiply[Power[e, 2], Power[Multiply[2, c], -1]], Int[Multiply[1, Power[Add[d, Multiply[q, Power[x, Multiply[n, Power[2, -1]]]], Multiply[e, Power[x, n]]], -1]], x]], Star[Multiply[Power[e, 2], Power[Multiply[2, c], -1]], Int[Multiply[1, Power[Add[d, Multiply[-1, q, Power[x, Multiply[n, Power[2, -1]]]], Multiply[e, Power[x, n]]], -1]], x]]]]
```

## [Chapter04.Section04_01_02_01.ProofsReductionFormulas](units/Chapter04.Section04_01_02_01.ProofsReductionFormulas.md)

### 4.1.2.1 #7 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[Add[m, n], 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.1 #11, `OSR.Rubi.rubi04_01_02_01Rule011TwoPowersOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules010To013WithPowersOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IGtQ[Add[m, Multiply[-1, 1, Power[2, -1]]], 0], Not[LtQ[n, -1]], Not[And[IGtQ[Add[n, Multiply[-1, 1, Power[2, -1]]], 0], LtQ[n, m]]], Not[And[ILtQ[Add[m, n], 0], GtQ[Add[Multiply[2, m], n, 1], 0]]]}
result:     Add[Multiply[-1, b, Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Power[Multiply[f, Add[m, n]], -1]], Star[Multiply[a, Add[Multiply[2, m], Multiply[-1, 1]], Power[Add[m, n], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n]], x]]]
```

## [Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation](units/Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation.md)

### 1.2.3.3 #18 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule018BinomialOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[Multiply[-1, a], Power[e, 2]]], 0]`; `NeQ[a, 0]`; `NeQ[d, 0]`; `Defined[Rt[Multiply[Multiply[-2, d], e], 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (same family).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[a_, Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], NegQ[Multiply[d, e]]}
result:     With[{Set[q, Rt[Multiply[-2, d, e], 2]]}, Add[Star[Multiply[d, Power[Multiply[2, a], -1]], Int[Multiply[Add[d, Multiply[-1, q, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[d, Multiply[-1, q, Power[x, Multiply[n, Power[2, -1]]]], Multiply[-1, e, Power[x, n]]], -1]], x]], Star[Multiply[d, Power[Multiply[2, a], -1]], Int[Multiply[Add[d, Multiply[q, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[d, Multiply[q, Power[x, Multiply[n, Power[2, -1]]]], Multiply[-1, e, Power[x, n]]], -1]], x]]]]
```

## [Chapter01.Section01_02_03_03.ProofsPolynomialReductions](units/Chapter01.Section01_02_03_03.ProofsPolynomialReductions.md)

### 1.2.3.3 #39 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule039TwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.3 #12, `OSR.Rubi.rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules012To013WithPowersOfBinomial` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, n, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[p, 0], NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0], IGtQ[n, 0], Not[IGtQ[q, 0]]}
result:     Add[Multiply[Power[c, p], Power[x, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]], Multiply[-1, d, Power[c, p], Add[Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]]], x]], x]]
```

## [Chapter01.Section01_01_03_02.ProofsReciprocalRoots](units/Chapter01.Section01_01_03_02.ProofsReciprocalRoots.md)

### 1.1.3.2 #76 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, p}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], ILtQ[Multiply[2, n], 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[c, -1]], Subst[Int[Multiply[Power[Add[a1, Multiply[b1, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Add[a2, Multiply[b2, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

## [Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm](units/Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm.md)

### 2.3 #8 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))), .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))), .ne (.var "n") (.int (-1)), .ne (.var "v1") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #7, `OSR.Rubi.rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (same family).
  Reason: It can also hold where RUBI's equations do not, if some parameters are 0.

```
pattern:    Int[Multiply[Power[x_, m.], Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, d, e, f, g, h, m, n}, x], LinearQ[v, x], EqQ[Multiply[e, Add[m, 1]], Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, Power[x, Add[m, 1]], Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

## [Chapter01.Section01_02_03_04.ProofsReciprocalRoots](units/Chapter01.Section01_02_03_04.ProofsReciprocalRoots.md)

### 1.2.3.4 #78 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[f, 0]`; `Or[IntegerQ[n], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, p, q}, x], EqQ[n2, Multiply[2, n]], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[f, -1]], Subst[Int[Multiply[Power[Add[d, Multiply[e, Power[f, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Add[a, Multiply[c, Power[f, Multiply[-2, n]], Power[x, Multiply[-2, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[f, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

## [Chapter01.Section01_01_03_02.ProofsReciprocalRoots](units/Chapter01.Section01_01_03_02.ProofsReciprocalRoots.md)

### 1.1.3.2 #75 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

## [Chapter01.Section01_01_03_04.ProofsReciprocalRoots](units/Chapter01.Section01_01_03_04.ProofsReciprocalRoots.md)

### 1.1.3.4 #58 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[e, 0]`; `Or[IntegerQ[n], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[e, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], p], Power[Add[c, Multiply[d, Power[e, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[e, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

## [Chapter01.Section01_02_04_02.ProofsQuotientBySquareRoot](units/Chapter01.Section01_02_04_02.ProofsQuotientBySquareRoot.md)

### 1.2.4.2 #3 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_04_02Rule003XPowerOverSqrtOfXPowerSumSubstitution`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule003XPowerOverSqrtOfXPowerSumSubstitution_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `EqQ[m, Add[Multiply[q, Power[2, -1]], Multiply[-1, 1]]]`; `NeQ[n, q]`; `NeQ[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For c = 0 the formula holds for every r.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (same family).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, q, r}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[m, Add[Multiply[q, Power[2, -1]], Multiply[-1, 1]]]}
result:     Star[Multiply[-2, Power[Add[n, Multiply[-1, q]], -1]], Subst[Int[Multiply[1, Power[Add[Multiply[4, a], Multiply[-1, Power[x, 2]]], -1]], x], x, Multiply[Power[x, Add[m, 1]], Add[Multiply[2, a], Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Power[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, r]]]], -1]]]]
```

## [Chapter01.Section01_04_01.ProofsSymbolicExponents](units/Chapter01.Section01_04_01.ProofsSymbolicExponents.md)

### 1.4.1 #69 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Power[Multiply[c., Power[x_, -1]], n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[c, Power[x, -1]]]]
```

## [Chapter01.Section01_02_01_01.ProofsRootSubstitutions](units/Chapter01.Section01_02_01_01.ProofsRootSubstitutions.md)

### 1.2.1.1 #22 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_01Rule022QuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule022QuadraticPowerSubstitution_holds_real`.
- Review: `Or[Not[IntegerQ[p]], GtQ[c, 0]]`; `Or[Not[IntegerQ[p]], GtQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0]]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value where a + b x + c x^2 is negative; at other points the formula also holds there.
- Closest exact range: 1.2.1.1 #18, `OSR.Rubi.rubi01_02_01_01Rule018QuadraticPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsLinearShift` (same family).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[Multiply[4, p]]}
result:     Star[Multiply[4, Sqrt[Power[Add[b, Multiply[2, c, x]], 2]], Power[Add[b, Multiply[2, c, x]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[4, Add[p, 1]], Multiply[-1, 1]]], Power[Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c], Multiply[4, c, Power[x, 4]]]], -1]], x], x, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[4, -1]]]]]
```

## [Chapter01.Section01_02_01_01.ProofsRootSubstitutions](units/Chapter01.Section01_02_01_01.ProofsRootSubstitutions.md)

### 1.2.1.1 #23 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_01Rule023QuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule023QuadraticPowerSubstitution_holds_real`.
- Review: `Or[Not[IntegerQ[p]], GtQ[c, 0]]`; `Or[Not[IntegerQ[p]], GtQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0]]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value where a + b x + c x^2 is negative; at other points the formula also holds there.
- Closest exact range: 1.2.1.1 #18, `OSR.Rubi.rubi01_02_01_01Rule018QuadraticPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsLinearShift` (same family).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[Multiply[3, p]]}
result:     Star[Multiply[3, Sqrt[Power[Add[b, Multiply[2, c, x]], 2]], Power[Add[b, Multiply[2, c, x]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[3, Add[p, 1]], Multiply[-1, 1]]], Power[Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c], Multiply[4, c, Power[x, 3]]]], -1]], x], x, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]]]]
```

## [Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm](units/Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm.md)

### 2.3 #7 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))), .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))), .ne (.var "n") (.int (-1)), .ne (.var "v1") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #6, `OSR.Rubi.rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (same family).
  Reason: It can also hold where RUBI's equations do not, if some parameters are 0.

```
pattern:    Int[Multiply[Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, d, e, f, g, h, n}, x], LinearQ[v, x], EqQ[e, Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, x, Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

## [Chapter01.Section01_01_03_06.ProofsSymbolicExponents](units/Chapter01.Section01_01_03_06.ProofsSymbolicExponents.md)

### 1.1.3.6 #23 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, p, q, r}, x], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[Multiply[g, x], m], Power[Power[x, -1], m]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]]], p], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], q], Power[Add[e, Multiply[f, Power[x, Multiply[-1, n]]]], r], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

## [Chapter01.Section01_01_03_06.ProofsReciprocalRoots](units/Chapter01.Section01_01_03_06.ProofsReciprocalRoots.md)

### 1.1.3.6 #22 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_complex`.
- Review: `RationalQ[m]`; `NeQ[g, 0]`; `Or[IntegerQ[n], GtQ[g, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, p, q, r}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[g, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Add[c, Multiply[d, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], q], Power[Add[e, Multiply[f, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], r], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[g, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

## [Chapter01.Section01_01_03_04.ProofsSymbolicExponents](units/Chapter01.Section01_01_03_04.ProofsSymbolicExponents.md)

### 1.1.3.4 #59 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p, q}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[Multiply[e, x], m], Power[Power[x, -1], m]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]]], p], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], q], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

## [Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesByRotation](units/Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesByRotation.md)

### 1.1.3.1 #8 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule008OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Star[Multiply[r, Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[r, Multiply[s, x]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}]]]]]
```

## [Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesByRotation](units/Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesByRotation.md)

### 1.1.3.1 #9 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule009OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Star[Multiply[r, Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[r, Multiply[-1, s, x]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}]]]]]
```

## [Chapter01.Section01_01_03_02.ProofsWithPrincipalValuesOfQuarterPowers](units/Chapter01.Section01_01_03_02.ProofsWithPrincipalValuesOfQuarterPowers.md)

### 1.1.3.2 #41 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule041XPowerOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_complex`.
- Review: `NeQ[Rt[Multiply[a, Power[b, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The samples found no failure inside the conditions.
- Closest exact range: 1.1.3.2 #43, `OSR.Rubi.rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules039To046ByExpansion` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[n, Power[4, -1]], 0], IGtQ[m, 0], LtQ[m, Add[n, Multiply[-1, 1]]], GtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], 4]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], 4]]]}, Add[Star[Multiply[Power[s, 3], Power[Multiply[2, Sqrt[2], b, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[4, -1]]]], Power[Add[Power[r, 2], Multiply[-1, Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]], Multiply[-1, Star[Multiply[Power[s, 3], Power[Multiply[2, Sqrt[2], b, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[4, -1]]]], Power[Add[Power[r, 2], Multiply[Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]]]]]
```

## [Chapter01.Section01_01_02_04.ProofsSymbolicExponents](units/Chapter01.Section01_01_02_04.ProofsSymbolicExponents.md)

### 1.1.2.4 #4 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.1.2.4 #65, `OSR.Rubi.rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsSymbolicExponents` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], p]], x], x, Power[x, 2]]]
```

## [Chapter05.Section05_01_02.ProofsRule004PowerOfLinearInArccosOverXSubstitution](units/Chapter05.Section05_01_02.ProofsRule004PowerOfLinearInArccosOverXSubstitution.md)

### 5.1.2 #4 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution`. Current proof: `OSR.Rubi.rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ, at c = 0 the written substitution is arccos(0) = π/2, where its residual tangent is undefined. The proof covers every c ≠ 0 wherever the source has a value.
- Closest exact range: 5.1.2 #3, `OSR.Rubi.rubi05_01_02Rule003PowerOfLinearInArcsinOverXSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_02.ProofsRule003PowerOfLinearInArcsinOverXSubstitution` (same family).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[n, 0]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Tan[x]], x], x, Acos[Multiply[c, x]]]]
```

## [Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules096To097OfTwoLinearPowersByReduction](units/Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules096To097OfTwoLinearPowersByReduction.md)

### 1.2.1.4 #97 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `IntegerQ[p]`; `NeQ[Add[m, n, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IGtQ[p, 0], NeQ[Add[m, n, Multiply[2, p], 1], 0], Or[IntegerQ[n], Not[IntegerQ[m]]]}
result:     Add[Multiply[Power[c, p], Power[Add[d, Multiply[e, x]], Add[m, Multiply[2, p]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1]], Multiply[1, Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], ExpandToSum[Add[Multiply[g, Add[m, n, Multiply[2, p], 1], Add[Multiply[Power[e, Multiply[2, p]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], Multiply[-1, Power[c, p], Power[Add[d, Multiply[e, x]], Multiply[2, p]]]]], Multiply[-1, Power[c, p], Add[Multiply[e, f], Multiply[-1, d, g]], Add[m, Multiply[2, p]], Power[Add[d, Multiply[e, x]], Add[Multiply[2, p], Multiply[-1, 1]]]]], x]], x]]]
```

## [Chapter01.Section01_02_04_01.ProofsQuotientBySquareRoot](units/Chapter01.Section01_02_04_01.ProofsQuotientBySquareRoot.md)

### 1.2.4.1 #4 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution`. Current proof: `OSR.Rubi.rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, 2]]]`; `NeQ[n, 2]`; `NeQ[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For c = 0 the formula holds for every r.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (same family).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[Multiply[a., Power[x_, 2]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, r}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, 2]]], PosQ[Add[n, Multiply[-1, 2]]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Star[Multiply[-2, Power[Add[n, Multiply[-1, 2]], -1]], Subst[Int[Multiply[1, Power[Add[Multiply[4, a], Multiply[-1, Power[x, 2]]], -1]], x], x, Multiply[x, Add[Multiply[2, a], Multiply[b, Power[x, Add[n, Multiply[-1, 2]]]]], Power[Sqrt[Add[Multiply[a, Power[x, 2]], Multiply[b, Power[x, n]], Multiply[c, Power[x, r]]]], -1]]]]
```

## [Chapter07.Section07_03_03Version4_16.ProofsLocallyConstantFactor](units/Chapter07.Section07_03_03Version4_16.ProofsLocallyConstantFactor.md)

### 7.3.3 #38 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[p]], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Power[x, Multiply[2, p]], Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Power[Add[1, Multiply[c, Power[x, 2], Power[d, -1]]], p], -1], Int[Multiply[u, Power[Power[x, Multiply[2, p]], -1], Power[Add[1, Multiply[c, Power[x, 2], Power[d, -1]]], p], Power[E, Multiply[n, Atanh[Multiply[a, x]]]]], x]]
```

## [Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesOfQuarterPowers](units/Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesOfQuarterPowers.md)

### 1.1.3.1 #14 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule014OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule014OneOverBinomialExpansion_holds_real`.
- Review: `NeQ[Rt[Multiply[a, Power[b, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The samples found no failure inside the conditions.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[n, Power[4, -1]], 1], GtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], 4]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], 4]]]}, Add[Star[Multiply[r, Power[Multiply[2, Sqrt[2], a], -1]], Int[Multiply[Add[Multiply[Sqrt[2], r], Multiply[-1, s, Power[x, Multiply[n, Power[4, -1]]]]], Power[Add[Power[r, 2], Multiply[-1, Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]], Star[Multiply[r, Power[Multiply[2, Sqrt[2], a], -1]], Int[Multiply[Add[Multiply[Sqrt[2], r], Multiply[s, Power[x, Multiply[n, Power[4, -1]]]]], Power[Add[Power[r, 2], Multiply[Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]]]]
```
