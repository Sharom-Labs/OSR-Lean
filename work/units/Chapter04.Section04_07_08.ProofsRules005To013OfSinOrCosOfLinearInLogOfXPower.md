# Chapter04.Section04_07_08.ProofsRules005To013OfSinOrCosOfLinearInLogOfXPower: 4.7.8 u trig(a+b log(c x^n))^p

File: `OSR/Rubi/Chapter04/Section04_07_08/ProofsRules005To013OfSinOrCosOfLinearInLogOfXPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.7.8 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0), .ne (.var "p") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The selection excludes p = 0 at a = 1/2, c = 2, b = d = n = 1 and x = 1/2. The Jacobian change of variables works for any defined trigonometric weight.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Power[Sin[Multiply[d., Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]]]], p.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], Or[NeQ[c, 1], NeQ[n, 1]]}
result:     Star[Multiply[x, Power[Multiply[n, Power[Multiply[c, Power[x, n]], Multiply[1, Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[1, Power[n, -1]], Multiply[-1, 1]]], Power[Sin[Multiply[d, Add[a, Multiply[b, Log[x]]]]], p]], x], x, Multiply[c, Power[x, n]]]]
```

### 4.7.8 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0), .ne (.var "p") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The selection excludes p = 0 at a = 1/2, c = 2, b = d = n = 1 and x = 1/2. The Jacobian change of variables works for any defined trigonometric weight.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Power[Cos[Multiply[d., Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]]]], p.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], Or[NeQ[c, 1], NeQ[n, 1]]}
result:     Star[Multiply[x, Power[Multiply[n, Power[Multiply[c, Power[x, n]], Multiply[1, Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[1, Power[n, -1]], Multiply[-1, 1]]], Power[Cos[Multiply[d, Add[a, Multiply[b, Log[x]]]]], p]], x], x, Multiply[c, Power[x, n]]]]
```
