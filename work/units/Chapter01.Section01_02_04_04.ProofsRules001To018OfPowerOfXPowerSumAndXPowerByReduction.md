# Chapter01.Section01_02_04_04.ProofsRules001To018OfPowerOfXPowerSumAndXPowerByReduction: 1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_04/ProofsRules001To018OfPowerOfXPowerSumAndXPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.4.4 #14 `rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewriting` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewriting_holds_complex_integer_exponents`, `rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (j, m, r): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.4.4 #14, `OSR.Rubi.rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_04_04.ProofsMonomialRoots` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Add[A_, Multiply[B., Power[x_, j.]]], Power[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, A, B, m, n, q}, x], EqQ[j, Add[n, Multiply[-1, q]]], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Or[EqQ[m, Multiply[1, Power[2, -1]]], EqQ[m, Multiply[-1, Power[2, -1]]]], EqQ[n, 3], EqQ[q, 1]}
result:     Star[Multiply[Power[x, Multiply[q, Power[2, -1]]], Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]], Power[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, q, Power[2, -1]]]], Add[A, Multiply[B, Power[x, Add[n, Multiply[-1, q]]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]], -1]], x]]
```
