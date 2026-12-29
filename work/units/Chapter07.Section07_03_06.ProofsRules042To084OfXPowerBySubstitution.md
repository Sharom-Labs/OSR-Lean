# Chapter07.Section07_03_06.ProofsRules042To084OfXPowerBySubstitution: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRules042To084OfXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.3.6 #42 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution_holds_real`.
- Review: `IntegerQ[m]`; `GeQ[n, -2]`; `GeQ[2, n]`; `NeQ[n, 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.39).

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n_, Atanh[Multiply[c., Add[a_, Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], ILtQ[m, 0], LtQ[-1, n, 1]}
result:     Star[Multiply[4, Power[Multiply[n, Power[b, Add[m, 1]], Power[c, Add[m, 1]]], -1]], Subst[Int[Multiply[Power[x, Multiply[2, Power[n, -1]]], Power[Add[-1, Multiply[-1, a, c], Multiply[Add[1, Multiply[-1, a, c]], Power[x, Multiply[2, Power[n, -1]]]]], m], Power[Power[Add[1, Power[x, Multiply[2, Power[n, -1]]]], Add[m, 2]], -1]], x], x, Multiply[Power[Add[1, Multiply[c, Add[a, Multiply[b, x]]]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, c, Add[a, Multiply[b, x]]]], Multiply[n, Power[2, -1]]], -1]]]]
```

### 7.3.6 #42 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution_holds_complex`.
- Review: `IntegerQ[m]`; `GeQ[n, -2]`; `GeQ[2, n]`; `NeQ[n, 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.39).

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n_, Atanh[Multiply[c., Add[a_, Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], ILtQ[m, 0], LtQ[-1, n, 1]}
result:     Star[Multiply[4, Power[Multiply[n, Power[b, Add[m, 1]], Power[c, Add[m, 1]]], -1]], Subst[Int[Multiply[Power[x, Multiply[2, Power[n, -1]]], Power[Add[-1, Multiply[-1, a, c], Multiply[Add[1, Multiply[-1, a, c]], Power[x, Multiply[2, Power[n, -1]]]]], m], Power[Power[Add[1, Power[x, Multiply[2, Power[n, -1]]]], Add[m, 2]], -1]], x], x, Multiply[Power[Add[1, Multiply[c, Add[a, Multiply[b, x]]]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, c, Add[a, Multiply[b, x]]]], Multiply[n, Power[2, -1]]], -1]]]]
```

### 7.3.6 #84 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution_holds_real`.
- Review: `IntegerQ[m]`; `GeQ[n, -2]`; `GeQ[2, n]`; `NeQ[n, 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.35).

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n_, Acoth[Multiply[c., Add[a_, Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], ILtQ[m, 0], LtQ[-1, n, 1]}
result:     Star[Multiply[-4, Power[Multiply[n, Power[b, Add[m, 1]], Power[c, Add[m, 1]]], -1]], Subst[Int[Multiply[Power[x, Multiply[2, Power[n, -1]]], Power[Add[1, Multiply[a, c], Multiply[Add[1, Multiply[-1, a, c]], Power[x, Multiply[2, Power[n, -1]]]]], m], Power[Power[Add[-1, Power[x, Multiply[2, Power[n, -1]]]], Add[m, 2]], -1]], x], x, Multiply[Power[Add[1, Multiply[1, Power[Multiply[c, Add[a, Multiply[b, x]]], -1]]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, 1, Power[Multiply[c, Add[a, Multiply[b, x]]], -1]]], Multiply[n, Power[2, -1]]], -1]]]]
```

### 7.3.6 #84 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution_holds_complex`.
- Review: `IntegerQ[m]`; `GeQ[n, -2]`; `GeQ[2, n]`; `NeQ[n, 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.35).

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n_, Acoth[Multiply[c., Add[a_, Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], ILtQ[m, 0], LtQ[-1, n, 1]}
result:     Star[Multiply[-4, Power[Multiply[n, Power[b, Add[m, 1]], Power[c, Add[m, 1]]], -1]], Subst[Int[Multiply[Power[x, Multiply[2, Power[n, -1]]], Power[Add[1, Multiply[a, c], Multiply[Add[1, Multiply[-1, a, c]], Power[x, Multiply[2, Power[n, -1]]]]], m], Power[Power[Add[-1, Power[x, Multiply[2, Power[n, -1]]]], Add[m, 2]], -1]], x], x, Multiply[Power[Add[1, Multiply[1, Power[Multiply[c, Add[a, Multiply[b, x]]], -1]]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, 1, Power[Multiply[c, Add[a, Multiply[b, x]]], -1]]], Multiply[n, Power[2, -1]]], -1]]]]
```
