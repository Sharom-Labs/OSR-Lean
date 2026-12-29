# Chapter01.Section01_02_04_02.ProofsReductions: 1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_02/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

18 open tasks, easiest first.
### 1.2.4.2 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #49, `OSR.Rubi.rubi01_02_01_03Version4_16Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules048To056OfLinearPowerAndLinear` (similarity 0.82).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1], RationalQ[m, q], LtQ[Add[m, Multiply[p, q], 1], Add[n, Multiply[-1, q]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, q], 1]], Add[Power[b, 2], Multiply[-1, 2, a, c], Multiply[b, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, q]]], Add[Multiply[Power[b, 2], Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[p, 1]], 1]], Multiply[-1, 2, a, c, Add[m, Multiply[p, q], Multiply[2, Add[n, Multiply[-1, q]], Add[p, 1]], 1]], Multiply[b, c, Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```

### 1.2.4.2 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule014XPowerTimesPowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #49, `OSR.Rubi.rubi01_02_01_03Version4_16Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules048To056OfLinearPowerAndLinear` (similarity 0.82).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1], RationalQ[m, q], LtQ[Add[m, Multiply[p, q], 1], Add[n, Multiply[-1, q]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, q], 1]], Add[Power[b, 2], Multiply[-1, 2, a, c], Multiply[b, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, q]]], Add[Multiply[Power[b, 2], Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[p, 1]], 1]], Multiply[-1, 2, a, c, Add[m, Multiply[p, q], Multiply[2, Add[n, Multiply[-1, q]], Add[p, 1]], 1]], Multiply[b, c, Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```

### 1.2.4.2 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `IntegerQ[n]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.8).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1], RationalQ[m, q], GtQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, 2, n], q, 1]], Add[Multiply[2, a], Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2, n], q]], Add[Multiply[2, a, Add[m, Multiply[p, q], Multiply[-1, 2, Add[n, Multiply[-1, q]]], 1]], Multiply[b, Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[Multiply[2, p], 1]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```

### 1.2.4.2 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `IntegerQ[n]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.8).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1], RationalQ[m, q], GtQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, 2, n], q, 1]], Add[Multiply[2, a], Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2, n], q]], Add[Multiply[2, a, Add[m, Multiply[p, q], Multiply[-1, 2, Add[n, Multiply[-1, q]]], 1]], Multiply[b, Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[Multiply[2, p], 1]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```

### 1.2.4.2 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `IntegerQ[n]`; `NeQ[c, 0]`; `NeQ[Add[m, Multiply[-1, p, q], Multiply[2, n, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #11, `OSR.Rubi.rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GeQ[p, -1], LtQ[p, 0], RationalQ[m, q], GtQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, 2, n], q, 1]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[p, q], Multiply[2, Add[n, Multiply[-1, q]], p], 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, Add[m, Multiply[p, q], Multiply[2, Add[n, Multiply[-1, q]], p], 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2, Add[n, Multiply[-1, q]]]]], Add[Multiply[a, Add[m, Multiply[p, q], Multiply[-1, 2, Add[n, Multiply[-1, q]]], 1]], Multiply[b, Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[p, Multiply[-1, 1]]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p]], x]]]]
```

### 1.2.4.2 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `IntegerQ[n]`; `NeQ[c, 0]`; `NeQ[Add[m, Multiply[-1, p, q], Multiply[2, n, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #11, `OSR.Rubi.rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GeQ[p, -1], LtQ[p, 0], RationalQ[m, q], GtQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, 2, n], q, 1]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[p, q], Multiply[2, Add[n, Multiply[-1, q]], p], 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, Add[m, Multiply[p, q], Multiply[2, Add[n, Multiply[-1, q]], p], 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2, Add[n, Multiply[-1, q]]]]], Add[Multiply[a, Add[m, Multiply[p, q], Multiply[-1, 2, Add[n, Multiply[-1, q]]], 1]], Multiply[b, Add[m, Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[p, Multiply[-1, 1]]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p]], x]]]]
```

### 1.2.4.2 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `IntegerQ[n]`; `EqQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]`; `NeQ[c, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #13, `OSR.Rubi.rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.76).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GeQ[p, -1], LtQ[p, 0], RationalQ[m, q], EqQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, 2, n], q, 1]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[2, c, Add[n, Multiply[-1, q]], Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[2, c], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n], q]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p]], x]]]]
```

### 1.2.4.2 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `IntegerQ[n]`; `EqQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]`; `NeQ[c, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #13, `OSR.Rubi.rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.76).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GeQ[p, -1], LtQ[p, 0], RationalQ[m, q], EqQ[Add[m, Multiply[p, q], 1], Multiply[2, Add[n, Multiply[-1, q]]]]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, 2, n], q, 1]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[2, c, Add[n, Multiply[-1, q]], Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[2, c], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n], q]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p]], x]]]]
```

### 1.2.4.2 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `EqQ[Add[m, Multiply[p, q], 1], Add[n, Multiply[-1, q]]]`; `NeQ[c, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.76).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GtQ[p, 0], RationalQ[m, q], EqQ[Add[m, Multiply[p, q], 1], Add[n, Multiply[-1, q]]]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, n], q, 1]], Add[b, Multiply[2, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p], Power[Multiply[2, c, Add[n, Multiply[-1, q]], Add[Multiply[2, p], 1]], -1]], Multiply[-1, Star[Multiply[p, Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[Multiply[2, c, Add[Multiply[2, p], 1]], -1]], Int[Multiply[Power[x, Add[m, q]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, Multiply[-1, 1]]]], x]]]]
```

### 1.2.4.2 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule008XPowerTimesPowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `EqQ[Add[m, Multiply[p, q], 1], Add[n, Multiply[-1, q]]]`; `NeQ[c, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.76).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GtQ[p, 0], RationalQ[m, q], EqQ[Add[m, Multiply[p, q], 1], Add[n, Multiply[-1, q]]]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, n], q, 1]], Add[b, Multiply[2, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p], Power[Multiply[2, c, Add[n, Multiply[-1, q]], Add[Multiply[2, p], 1]], -1]], Multiply[-1, Star[Multiply[p, Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[Multiply[2, c, Add[Multiply[2, p], 1]], -1]], Int[Multiply[Power[x, Add[m, q]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, Multiply[-1, 1]]]], x]]]]
```

### 1.2.4.2 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[m, Multiply[p, q], 1], Multiply[-1, Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]]]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.73).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1], RationalQ[m, p, q], EqQ[Add[m, Multiply[p, q], 1], Multiply[-1, Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, q], 1]], Add[Power[b, 2], Multiply[-1, 2, a, c], Multiply[b, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[Add[Multiply[2, a, c], Multiply[-1, Power[b, 2], Add[p, 2]]], Power[Multiply[a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, q]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```

### 1.2.4.2 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule012XPowerTimesPowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[m, Multiply[p, q], 1], Multiply[-1, Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]]]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.73).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1], RationalQ[m, p, q], EqQ[Add[m, Multiply[p, q], 1], Multiply[-1, Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, q], 1]], Add[Power[b, 2], Multiply[-1, 2, a, c], Multiply[b, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[Add[Multiply[2, a, c], Multiply[-1, Power[b, 2], Add[p, 2]]], Power[Multiply[a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, q]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```

### 1.2.4.2 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `EqQ[Add[m, Multiply[p, q], 1], Multiply[-2, Add[n, Multiply[-1, q]], Add[p, 1]]]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #13, `OSR.Rubi.rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.75).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GeQ[p, -1], LtQ[p, 0], RationalQ[m, q], EqQ[Add[m, Multiply[p, q], 1], Multiply[-2, Add[n, Multiply[-1, q]], Add[p, 1]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, q], 1]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[2, a, Add[n, Multiply[-1, q]], Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[2, a], -1]], Int[Multiply[Power[x, Add[m, n, Multiply[-1, q]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p]], x]]]]
```

### 1.2.4.2 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule017XPowerTimesPowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `EqQ[Add[m, Multiply[p, q], 1], Multiply[-2, Add[n, Multiply[-1, q]], Add[p, 1]]]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #13, `OSR.Rubi.rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.75).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], GeQ[p, -1], LtQ[p, 0], RationalQ[m, q], EqQ[Add[m, Multiply[p, q], 1], Multiply[-2, Add[n, Multiply[-1, q]], Add[p, 1]]]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, q], 1]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[2, a, Add[n, Multiply[-1, q]], Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[2, a], -1]], Int[Multiply[Power[x, Add[m, n, Multiply[-1, q]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p]], x]]]]
```

### 1.2.4.2 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_real`.
- Review: `EqQ[m, Multiply[Add[Multiply[3, n], -1], Power[2, -1]]]`; `EqQ[q, Add[n, -1]]`; `EqQ[r, Add[n, 1]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #64, `OSR.Rubi.rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[m, Multiply[Add[Multiply[3, n], Multiply[-1, 1]], Power[2, -1]]], EqQ[q, Add[n, Multiply[-1, 1]]], EqQ[r, Add[n, 1]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[Power[x, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Add[Multiply[4, a], Multiply[2, b, x]], Power[Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[Multiply[a, Power[x, Add[n, Multiply[-1, 1]]]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[n, 1]]]]]], -1]]
```

### 1.2.4.2 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule006XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_complex`.
- Review: `EqQ[m, Multiply[Add[Multiply[3, n], -1], Power[2, -1]]]`; `EqQ[q, Add[n, -1]]`; `EqQ[r, Add[n, 1]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #64, `OSR.Rubi.rubi01_02_02_04Version4_16Rule064XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[m, Multiply[Add[Multiply[3, n], Multiply[-1, 1]], Power[2, -1]]], EqQ[q, Add[n, Multiply[-1, 1]]], EqQ[r, Add[n, 1]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[Power[x, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Add[Multiply[4, a], Multiply[2, b, x]], Power[Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[Multiply[a, Power[x, Add[n, Multiply[-1, 1]]]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[n, 1]]]]]], -1]]
```

### 1.2.4.2 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_real`.
- Review: `EqQ[m, Multiply[3, Add[n, -1], Power[2, -1]]]`; `EqQ[q, Add[n, -1]]`; `EqQ[r, Add[n, 1]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.69).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[m, Multiply[3, Add[n, Multiply[-1, 1]], Power[2, -1]]], EqQ[q, Add[n, Multiply[-1, 1]]], EqQ[r, Add[n, 1]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[-2, Power[x, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Add[b, Multiply[2, c, x]], Power[Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[Multiply[a, Power[x, Add[n, Multiply[-1, 1]]]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[n, 1]]]]]], -1]]
```

### 1.2.4.2 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule005XPowerOverThreeHalvesPowerOfXPowerSumClosedForm_holds_complex`.
- Review: `EqQ[m, Multiply[3, Add[n, -1], Power[2, -1]]]`; `EqQ[q, Add[n, -1]]`; `EqQ[r, Add[n, 1]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.69).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[m, Multiply[3, Add[n, Multiply[-1, 1]], Power[2, -1]]], EqQ[q, Add[n, Multiply[-1, 1]]], EqQ[r, Add[n, 1]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[-2, Power[x, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Add[b, Multiply[2, c, x]], Power[Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[Multiply[a, Power[x, Add[n, Multiply[-1, 1]]]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[n, 1]]]]]], -1]]
```
