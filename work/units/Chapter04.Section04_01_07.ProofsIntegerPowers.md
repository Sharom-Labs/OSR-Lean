# Chapter04.Section04_01_07.ProofsIntegerPowers: 4.1.7 (d trig)^m (a+b (c sin)^n)^p

File: `OSR/Rubi/Chapter04/Section04_01_07/ProofsIntegerPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.7 #73 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting_holds_real`.
- Review: `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.5.4.1 #11, `OSR.Rubi.rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules011To012WithPowersOfLinearInCsc` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], m_], Power[Add[a_, Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, n, p}, x], Not[IntegerQ[m]], IntegersQ[n, p]}
result:     Star[Power[d, Multiply[n, p]], Int[Multiply[Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Add[m, Multiply[-1, n, p]]], Power[Add[b, Multiply[a, Power[Csc[Add[e, Multiply[f, x]]], n]]], p]], x]]
```

### 4.1.7 #73 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting_holds_complex`.
- Review: `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.5.4.1 #11, `OSR.Rubi.rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules011To012WithPowersOfLinearInCsc` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], m_], Power[Add[a_, Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, n, p}, x], Not[IntegerQ[m]], IntegersQ[n, p]}
result:     Star[Power[d, Multiply[n, p]], Int[Multiply[Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Add[m, Multiply[-1, n, p]]], Power[Add[b, Multiply[a, Power[Csc[Add[e, Multiply[f, x]]], n]]], p]], x]]
```
