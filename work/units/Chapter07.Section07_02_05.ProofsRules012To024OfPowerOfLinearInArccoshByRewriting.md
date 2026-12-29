# Chapter07.Section07_02_05.ProofsRules012To024OfPowerOfLinearInArccoshByRewriting: 7.2.5 u (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_05/ProofsRules012To024OfPowerOfLinearInArccoshByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

10 open tasks, easiest first.
### 7.2.5 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.76).

```
pattern:    Int[Multiply[Log[Multiply[h., Power[Add[f., Multiply[g., x_]], m.]]], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]]}
result:     Star[Multiply[Power[Multiply[-1, d], IntPart[p]], Power[Add[d, Multiply[e, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Log[Multiply[h, Power[Add[f, Multiply[g, x]], m]]], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```

### 7.2.5 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.76).

```
pattern:    Int[Multiply[Log[Multiply[h., Power[Add[f., Multiply[g., x_]], m.]]], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]]}
result:     Star[Multiply[Power[Multiply[-1, d], IntPart[p]], Power[Add[d, Multiply[e, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Log[Multiply[h, Power[Add[f, Multiply[g, x]], m]]], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```

### 7.2.5 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real`.
- Review: `EqQ[Add[e1, Multiply[-1, c, d1]], 0]`; `EqQ[Add[e2, Multiply[c, d2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #61, `OSR.Rubi.rubi01_01_02_08Rule061XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules060To062OfXPowerAndLinearPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g, n}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], Not[And[GtQ[d1, 0], LtQ[d2, 0]]]}
result:     Star[Multiply[Power[Multiply[-1, d1, d2], IntPart[p]], Power[Add[d1, Multiply[e1, x]], FracPart[p]], Power[Add[d2, Multiply[e2, x]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```

### 7.2.5 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex`.
- Review: `EqQ[Add[e1, Multiply[-1, c, d1]], 0]`; `EqQ[Add[e2, Multiply[c, d2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #61, `OSR.Rubi.rubi01_01_02_08Rule061XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules060To062OfXPowerAndLinearPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g, n}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], Not[And[GtQ[d1, 0], LtQ[d2, 0]]]}
result:     Star[Multiply[Power[Multiply[-1, d1, d2], IntPart[p]], Power[Add[d1, Multiply[e1, x]], FracPart[p]], Power[Add[d2, Multiply[e2, x]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```

### 7.2.5 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #29, `OSR.Rubi.rubi05_01_05Rule029HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.73).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d1, 0], LtQ[d2, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d1, Multiply[e1, x]]], Sqrt[Add[d2, Multiply[e2, x]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 7.2.5 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #29, `OSR.Rubi.rubi05_01_05Rule029HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.73).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d1, 0], LtQ[d2, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d1, Multiply[e1, x]]], Sqrt[Add[d2, Multiply[e2, x]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 7.2.5 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], IntegerQ[m]}
result:     Star[Multiply[Power[Multiply[-1, d], IntPart[p]], Power[Add[d, Multiply[e, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```

### 7.2.5 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], IntegerQ[m]}
result:     Star[Multiply[Power[Multiply[-1, d], IntPart[p]], Power[Add[d, Multiply[e, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```

### 7.2.5 #24 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real`.
- Review: `EqQ[Add[e1, Multiply[-1, c, d1]], 0]`; `EqQ[Add[e2, Multiply[c, d2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #61, `OSR.Rubi.rubi01_01_02_08Rule061XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules060To062OfXPowerAndLinearPowerAndQuadraticBinomialPowerByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Log[Multiply[h., Power[Add[f., Multiply[g., x_]], m.]]], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g, h, m, n}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], Not[And[GtQ[d1, 0], LtQ[d2, 0]]]}
result:     Star[Multiply[Power[Multiply[-1, d1, d2], IntPart[p]], Power[Add[d1, Multiply[e1, x]], FracPart[p]], Power[Add[d2, Multiply[e2, x]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Log[Multiply[h, Power[Add[f, Multiply[g, x]], m]]], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```

### 7.2.5 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting`. Current proof: `OSR.Rubi.rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex`.
- Review: `EqQ[Add[e1, Multiply[-1, c, d1]], 0]`; `EqQ[Add[e2, Multiply[c, d2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #61, `OSR.Rubi.rubi01_01_02_08Rule061XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules060To062OfXPowerAndLinearPowerAndQuadraticBinomialPowerByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Log[Multiply[h., Power[Add[f., Multiply[g., x_]], m.]]], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g, h, m, n}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], Not[And[GtQ[d1, 0], LtQ[d2, 0]]]}
result:     Star[Multiply[Power[Multiply[-1, d1, d2], IntPart[p]], Power[Add[d1, Multiply[e1, x]], FracPart[p]], Power[Add[d2, Multiply[e2, x]], FracPart[p]], Power[Multiply[Power[Add[-1, Multiply[c, x]], FracPart[p]], Power[Add[1, Multiply[c, x]], FracPart[p]]], -1]], Int[Multiply[Log[Multiply[h, Power[Add[f, Multiply[g, x]], m]]], Power[Add[-1, Multiply[c, x]], p], Power[Add[1, Multiply[c, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]
```
