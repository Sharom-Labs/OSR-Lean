# Chapter01.Section01_02_04_01.ProofsReductions: 1.2.4.1 (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_01/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.4.1 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_01Rule007PowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_01Rule007PowerOfXPowerSumReduction_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.83).

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, q}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1]}
result:     Add[Multiply[-1, Power[x, Add[Multiply[-1, q], 1]], Add[Power[b, 2], Multiply[-1, 2, a, c], Multiply[b, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Multiply[-1, q]], Add[Multiply[Add[Multiply[p, q], 1], Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], Multiply[b, c, Add[Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```

### 1.2.4.1 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_01Rule007PowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_02_04_01Rule007PowerOfXPowerSumReduction_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[a, 0]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.83).

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, q}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1]}
result:     Add[Multiply[-1, Power[x, Add[Multiply[-1, q], 1]], Add[Power[b, 2], Multiply[-1, 2, a, c], Multiply[b, c, Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[a, Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[x, Multiply[-1, q]], Add[Multiply[Add[Multiply[p, q], 1], Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[Add[n, Multiply[-1, q]], Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], Multiply[b, c, Add[Multiply[p, q], Multiply[Add[n, Multiply[-1, q]], Add[Multiply[2, p], 3]], 1], Power[x, Add[n, Multiply[-1, q]]]]], Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], Add[p, 1]]], x]]]
```
