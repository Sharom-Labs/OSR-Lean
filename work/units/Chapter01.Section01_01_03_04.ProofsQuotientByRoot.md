# Chapter01.Section01_01_03_04.ProofsQuotientByRoot: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsQuotientByRoot.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.4 #56 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `RationalQ[p]`; `IntegerQ[Add[p, Multiply[Add[m, 1], Power[n, -1]]]]`; `IntegerQ[q]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], IGtQ[n, 0], RationalQ[m, p], IntegersQ[Add[p, Multiply[Add[m, 1], Power[n, -1]]], q], LtQ[-1, p, 0]}
result:     With[{Set[k, Denominator[p]]}, Star[Multiply[k, Power[a, Add[p, Multiply[Add[m, 1], Power[n, -1]]]], Power[n, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1], Power[n, -1]], Multiply[-1, 1]]], Power[Add[c, Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, k]]], q], Power[Power[Add[1, Multiply[-1, b, Power[x, k]]], Add[p, q, Multiply[Add[m, 1], Power[n, -1]], 1]], -1]], x], x, Multiply[Power[x, Multiply[n, Power[k, -1]]], Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 1.1.3.4 #56 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `RationalQ[p]`; `IntegerQ[Add[p, Multiply[Add[m, 1], Power[n, -1]]]]`; `IntegerQ[q]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], IGtQ[n, 0], RationalQ[m, p], IntegersQ[Add[p, Multiply[Add[m, 1], Power[n, -1]]], q], LtQ[-1, p, 0]}
result:     With[{Set[k, Denominator[p]]}, Star[Multiply[k, Power[a, Add[p, Multiply[Add[m, 1], Power[n, -1]]]], Power[n, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1], Power[n, -1]], Multiply[-1, 1]]], Power[Add[c, Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, k]]], q], Power[Power[Add[1, Multiply[-1, b, Power[x, k]]], Add[p, q, Multiply[Add[m, 1], Power[n, -1]], 1]], -1]], x], x, Multiply[Power[x, Multiply[n, Power[k, -1]]], Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[k, -1]]], -1]]]]]
```
