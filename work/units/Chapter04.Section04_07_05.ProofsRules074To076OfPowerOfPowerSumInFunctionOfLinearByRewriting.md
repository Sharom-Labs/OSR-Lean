# Chapter04.Section04_07_05.ProofsRules074To076OfPowerOfPowerSumInFunctionOfLinearByRewriting: 4.7.5 Inert trig functions

File: `OSR/Rubi/Chapter04/Section04_07_05/ProofsRules074To076OfPowerOfPowerSumInFunctionOfLinearByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 4.7.5 #76 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting`. Current proof: `OSR.Rubi.rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_real`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #112, `OSR.Rubi.rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsHalfShiftWithMagnitude` (similarity 0.67).
  Reason: With x = 0, f = −1, d = a = n = 1 and the remaining coefficients zero, the integrand is −1 over both fields. The old rule excludes the integer exponent and its residual asks for a square root of −1, which is outside the root domain in both interpretations. Use the positive magnitude in the half shift and retain the sign or phase power; there is no extra parameter condition.

```
pattern:    Int[Multiply[u_, Power[Add[a_, Multiply[b., Power[F_[Add[d., Multiply[e., x_]]], p.]], Multiply[c., Power[F_[Add[d., Multiply[e., x_]]], q.]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], InertTrigQ[F], IntegerQ[n], NegQ[p]}
result:     Int[ActivateTrig[Multiply[u, Power[F[Add[d, Multiply[e, x]]], Multiply[n, p]], Power[Add[b, Multiply[a, Power[F[Add[d, Multiply[e, x]]], Multiply[-1, p]]], Multiply[c, Power[F[Add[d, Multiply[e, x]]], Add[q, Multiply[-1, p]]]]], n]]], x]
```

### 4.7.5 #76 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting`. Current proof: `OSR.Rubi.rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_complex`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #112, `OSR.Rubi.rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsHalfShiftWithMagnitude` (similarity 0.67).
  Reason: With x = 0, f = −1, d = a = n = 1 and the remaining coefficients zero, the integrand is −1 over both fields. The old rule excludes the integer exponent and its residual asks for a square root of −1, which is outside the root domain in both interpretations. Use the positive magnitude in the half shift and retain the sign or phase power; there is no extra parameter condition.

```
pattern:    Int[Multiply[u_, Power[Add[a_, Multiply[b., Power[F_[Add[d., Multiply[e., x_]]], p.]], Multiply[c., Power[F_[Add[d., Multiply[e., x_]]], q.]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], InertTrigQ[F], IntegerQ[n], NegQ[p]}
result:     Int[ActivateTrig[Multiply[u, Power[F[Add[d, Multiply[e, x]]], Multiply[n, p]], Power[Add[b, Multiply[a, Power[F[Add[d, Multiply[e, x]]], Multiply[-1, p]]], Multiply[c, Power[F[Add[d, Multiply[e, x]]], Add[q, Multiply[-1, p]]]]], n]]], x]
```

### 4.7.5 #75 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting`. Current proof: `OSR.Rubi.rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_real`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #112, `OSR.Rubi.rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsHalfShiftWithMagnitude` (similarity 0.63).
  Reason: With x = 0, f = −1, d = a = n = 1 and the remaining coefficients zero, the integrand is −1 over both fields. The old rule excludes the integer exponent and its residual asks for a square root of −1, which is outside the root domain in both interpretations. Use the positive magnitude in the half shift and retain the sign or phase power; there is no extra parameter condition.

```
pattern:    Int[Multiply[u_, Power[Add[Multiply[a_, Power[F_[Add[d., Multiply[e., x_]]], p.]], Multiply[b., Power[F_[Add[d., Multiply[e., x_]]], q.]], Multiply[c., Power[F_[Add[d., Multiply[e., x_]]], r.]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q, r}, x], InertTrigQ[F], IntegerQ[n], PosQ[Add[q, Multiply[-1, p]]], PosQ[Add[r, Multiply[-1, p]]]}
result:     Int[ActivateTrig[Multiply[u, Power[F[Add[d, Multiply[e, x]]], Multiply[n, p]], Power[Add[a, Multiply[b, Power[F[Add[d, Multiply[e, x]]], Add[q, Multiply[-1, p]]]], Multiply[c, Power[F[Add[d, Multiply[e, x]]], Add[r, Multiply[-1, p]]]]], n]]], x]
```

### 4.7.5 #75 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting`. Current proof: `OSR.Rubi.rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_complex`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #112, `OSR.Rubi.rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsHalfShiftWithMagnitude` (similarity 0.63).
  Reason: With x = 0, f = −1, d = a = n = 1 and the remaining coefficients zero, the integrand is −1 over both fields. The old rule excludes the integer exponent and its residual asks for a square root of −1, which is outside the root domain in both interpretations. Use the positive magnitude in the half shift and retain the sign or phase power; there is no extra parameter condition.

```
pattern:    Int[Multiply[u_, Power[Add[Multiply[a_, Power[F_[Add[d., Multiply[e., x_]]], p.]], Multiply[b., Power[F_[Add[d., Multiply[e., x_]]], q.]], Multiply[c., Power[F_[Add[d., Multiply[e., x_]]], r.]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q, r}, x], InertTrigQ[F], IntegerQ[n], PosQ[Add[q, Multiply[-1, p]]], PosQ[Add[r, Multiply[-1, p]]]}
result:     Int[ActivateTrig[Multiply[u, Power[F[Add[d, Multiply[e, x]]], Multiply[n, p]], Power[Add[a, Multiply[b, Power[F[Add[d, Multiply[e, x]]], Add[q, Multiply[-1, p]]]], Multiply[c, Power[F[Add[d, Multiply[e, x]]], Add[r, Multiply[-1, p]]]]], n]]], x]
```

### 4.7.5 #74 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting`. Current proof: `OSR.Rubi.rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_real`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #112, `OSR.Rubi.rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsHalfShiftWithMagnitude` (similarity 0.63).
  Reason: With x = 0, f = −1, d = a = n = 1 and the remaining coefficients zero, the integrand is −1 over both fields. The old rule excludes the integer exponent and its residual asks for a square root of −1, which is outside the root domain in both interpretations. Use the positive magnitude in the half shift and retain the sign or phase power; there is no extra parameter condition.

```
pattern:    Int[Multiply[u_, Power[Add[Multiply[a_, Power[F_[Add[c., Multiply[d., x_]]], p.]], Multiply[b., Power[F_[Add[c., Multiply[d., x_]]], q.]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p, q}, x], InertTrigQ[F], IntegerQ[n], PosQ[Add[q, Multiply[-1, p]]]}
result:     Int[ActivateTrig[Multiply[u, Power[F[Add[c, Multiply[d, x]]], Multiply[n, p]], Power[Add[a, Multiply[b, Power[F[Add[c, Multiply[d, x]]], Add[q, Multiply[-1, p]]]]], n]]], x]
```

### 4.7.5 #74 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting`. Current proof: `OSR.Rubi.rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_complex`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #112, `OSR.Rubi.rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsHalfShiftWithMagnitude` (similarity 0.63).
  Reason: With x = 0, f = −1, d = a = n = 1 and the remaining coefficients zero, the integrand is −1 over both fields. The old rule excludes the integer exponent and its residual asks for a square root of −1, which is outside the root domain in both interpretations. Use the positive magnitude in the half shift and retain the sign or phase power; there is no extra parameter condition.

```
pattern:    Int[Multiply[u_, Power[Add[Multiply[a_, Power[F_[Add[c., Multiply[d., x_]]], p.]], Multiply[b., Power[F_[Add[c., Multiply[d., x_]]], q.]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p, q}, x], InertTrigQ[F], IntegerQ[n], PosQ[Add[q, Multiply[-1, p]]]}
result:     Int[ActivateTrig[Multiply[u, Power[F[Add[c, Multiply[d, x]]], Multiply[n, p]], Power[Add[a, Multiply[b, Power[F[Add[c, Multiply[d, x]]], Add[q, Multiply[-1, p]]]]], n]]], x]
```
