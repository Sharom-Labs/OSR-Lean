# Chapter03.Section03_01_05.ProofsRule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution: 3.1.5 u (a+b log(c x^n))^p

File: `OSR/Rubi/Chapter03/Section03_01_05/ProofsRule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 3.1.5 #37 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #53, `OSR.Rubi.rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.89).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p.], Power[Add[d., Multiply[e., Log[Multiply[c., Power[x_, n.]]]]], q.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p, q}, x]}
result:     Star[Multiply[1, Power[n, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Add[d, Multiply[e, x]], q]], x], x, Log[Multiply[c, Power[x, n]]]]]
```

### 3.1.5 #37 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #53, `OSR.Rubi.rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.89).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p.], Power[Add[d., Multiply[e., Log[Multiply[c., Power[x_, n.]]]]], q.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p, q}, x]}
result:     Star[Multiply[1, Power[n, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Add[d, Multiply[e, x]], q]], x], x, Log[Multiply[c, Power[x, n]]]]]
```
