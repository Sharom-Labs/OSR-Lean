# Chapter05.Section05_01_03.ProofsRules030To032OfPowerOfLinearInArccosAndTwoLinearPowersByRewriting: 5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_03/ProofsRules030To032OfPowerOfLinearInArccosAndTwoLinearPowersByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.1.3 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_complex`.
- Review: `GtQ[Power[d, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions on d and g/e can't be weaker over ℂ. The formula compares √(d + e x) √(f + g x) with √(-d^2 g/e) √(1 - c^2 x^2). Both sides change their sign where the argument of a root crosses the negative real axis. If g/e is not negative or d is not real, the sign of one side changes at some x where the other one stays, so the formula fails on an open set of x.
- Closest exact range: 1.4.3 #38, `OSR.Rubi.rubi01_04_03Rule038LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.74).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0], GtQ[d, 0], LtQ[Multiply[g, Power[e, -1]], 0]}
result:     Star[Power[Multiply[-1, Power[d, 2], g, Power[e, -1]], q], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]]
```

### 5.1.3 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_complex`.
- Review: `GtQ[Power[d, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions on d and g/e can't be weaker over ℂ. The formula compares √(d + e x) √(f + g x) with √(-d^2 g/e) √(1 - c^2 x^2). Both sides change their sign where the argument of a root crosses the negative real axis. If g/e is not negative or d is not real, the sign of one side changes at some x where the other one stays, so the formula fails on an open set of x.
- Closest exact range: 1.4.3 #38, `OSR.Rubi.rubi01_04_03Rule038LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.74).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0], GtQ[d, 0], LtQ[Multiply[g, Power[e, -1]], 0]}
result:     Star[Power[Multiply[-1, Power[d, 2], g, Power[e, -1]], q], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]]
```
