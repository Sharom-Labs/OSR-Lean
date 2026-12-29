# Chapter02.Section02_03.ProofsLocallyConstantFactor: 2.3 Miscellaneous exponentials

File: `OSR/Rubi/Chapter02/Section02_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 2.3 #104 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule104FunctionTimesExpPowerRewriting`. Current proof: `OSR.Rubi.rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_complex`.
- Review: `Or[NeQ[Add[Multiply[Log[G], w1], Multiply[Multiply[-1, Log[F]], v1]], 0], OffCut[Add[a, Multiply[b, Multiply[Power[G, w0], Power[Power[F, v0], -1]]]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #99, `OSR.Rubi.rubi02_03Rule099ExpOfLinearPowerClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm` (similarity 0.71).

```
pattern:    Int[Multiply[u., Power[Add[Multiply[a., Power[F_, v_]], Multiply[b., Power[G_, w_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{F, G, a, b, n}, x], Not[IntegerQ[n]], LinearQ[{v, w}, x]}
result:     Star[Multiply[Power[Add[Multiply[a, Power[F, v]], Multiply[b, Power[G, w]]], n], Power[Multiply[Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[E, ExpandToSum[Add[Multiply[Log[G], w], Multiply[-1, Log[F], v]], x]]]], n]], -1]], Int[Multiply[u, Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[E, ExpandToSum[Add[Multiply[Log[G], w], Multiply[-1, Log[F], v]], x]]]], n]], x]]
```

### 2.3 #104 (release), real — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule104FunctionTimesExpPowerRewriting`. Current proof: `OSR.Rubi.rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_real`.
- Review: `Or[NeQ[Add[Multiply[Log[G], w1], Multiply[Multiply[-1, Log[F]], v1]], 0], OffCut[Add[a, Multiply[b, Multiply[Power[G, w0], Power[Power[F, v0], -1]]]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[u., Power[Add[Multiply[a., Power[F_, v_]], Multiply[b., Power[G_, w_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{F, G, a, b, n}, x], Not[IntegerQ[n]], LinearQ[{v, w}, x]}
result:     Star[Multiply[Power[Add[Multiply[a, Power[F, v]], Multiply[b, Power[G, w]]], n], Power[Multiply[Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[E, ExpandToSum[Add[Multiply[Log[G], w], Multiply[-1, Log[F], v]], x]]]], n]], -1]], Int[Multiply[u, Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[E, ExpandToSum[Add[Multiply[Log[G], w], Multiply[-1, Log[F], v]], x]]]], n]], x]]
```

### 2.3 #103 (release), real — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule103FunctionTimesExpPowerRewriting`. Current proof: `OSR.Rubi.rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_real`.
- Review: `Or[NeQ[Add[w1, Multiply[-1, v1]], 0], OffCut[Add[a, Multiply[b, Power[F, Add[w0, Multiply[-1, v0]]]]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.69).

```
pattern:    Int[Multiply[u., Power[Add[Multiply[a., Power[F_, v_]], Multiply[b., Power[F_, w_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, n}, x], Not[IntegerQ[n]], LinearQ[{v, w}, x]}
result:     Star[Multiply[Power[Add[Multiply[a, Power[F, v]], Multiply[b, Power[F, w]]], n], Power[Multiply[Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[F, ExpandToSum[Add[w, Multiply[-1, v]], x]]]], n]], -1]], Int[Multiply[u, Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[F, ExpandToSum[Add[w, Multiply[-1, v]], x]]]], n]], x]]
```

### 2.3 #103 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule103FunctionTimesExpPowerRewriting`. Current proof: `OSR.Rubi.rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_complex`.
- Review: `Or[NeQ[Add[w1, Multiply[-1, v1]], 0], OffCut[Add[a, Multiply[b, Power[F, Add[w0, Multiply[-1, v0]]]]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.69).

```
pattern:    Int[Multiply[u., Power[Add[Multiply[a., Power[F_, v_]], Multiply[b., Power[F_, w_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, n}, x], Not[IntegerQ[n]], LinearQ[{v, w}, x]}
result:     Star[Multiply[Power[Add[Multiply[a, Power[F, v]], Multiply[b, Power[F, w]]], n], Power[Multiply[Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[F, ExpandToSum[Add[w, Multiply[-1, v]], x]]]], n]], -1]], Int[Multiply[u, Power[F, Multiply[n, v]], Power[Add[a, Multiply[b, Power[F, ExpandToSum[Add[w, Multiply[-1, v]], x]]]], n]], x]]
```
