# Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules038To044OfTwoLinearPowersAndQuadraticBinomialPowerInUnevaluated: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsVersion4_16Rules038To044OfTwoLinearPowersAndQuadraticBinomialPowerInUnevaluated.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.1.4 #44 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .nint (.var "p"), .gt (.var "a") (.int 0), .gt (.var "d") (.int 0), .or (.nint (.var "m")) (.ge (.int 0) (.var "m")), .or (.nint (.var "n")) (.ge (.int 0) (.var "n")), .ne (.var "e") (.int 0), .ne (.var "m") (.int 0), .ne (.var "g") (.int 0), .ne (.var "n") (.int 0), .ne (.var "c") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the formula also holds for a > 0 and d < 0, but only off a branch cut. For other a, or other d with a > 0, (u v)^p = u^p v^p is false in an open set of x.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.72).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, m, n}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], GtQ[a, 0], GtQ[d, 0], Not[IGtQ[m, 0]], Not[IGtQ[n, 0]]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[f, Multiply[g, x]], n], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```
