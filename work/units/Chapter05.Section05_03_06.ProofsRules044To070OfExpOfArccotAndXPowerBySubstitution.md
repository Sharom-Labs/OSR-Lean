# Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution: 5.3.6 Exponentials of inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_06/ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 5.3.6 #55 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[c, p], Power[x, m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[-1, ImaginaryI, x, Power[a, -1]]], Multiply[ImaginaryI, n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[ImaginaryI, x, Power[a, -1]]], Multiply[ImaginaryI, n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.3.6 #52 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution_holds_complex`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[-1, ImaginaryI, x, Power[a, -1]]], Multiply[ImaginaryI, n, Power[2, -1]]], Power[Multiply[Power[x, 2], Power[Add[1, Multiply[ImaginaryI, x, Power[a, -1]]], Multiply[ImaginaryI, n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.3.6 #53 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.67).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[-1, ImaginaryI, x, Power[a, -1]]], Multiply[ImaginaryI, n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[ImaginaryI, x, Power[a, -1]]], Multiply[ImaginaryI, n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.3.6 #68 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution_holds_complex`.
- Review: `EqQ[c, Multiply[Power[a, 2], d]]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[c, Multiply[Power[a, 2], d]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[And[IntegerQ[Multiply[2, p]], IntegerQ[Add[p, Multiply[ImaginaryI, n, Power[2, -1]]]]]]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, ImaginaryI, x, Power[a, -1]]], Add[p, Multiply[ImaginaryI, n, Power[2, -1]]]], Power[Add[1, Multiply[ImaginaryI, x, Power[a, -1]]], Add[p, Multiply[-1, ImaginaryI, n, Power[2, -1]]]], Power[Power[x, 2], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.3.6 #70 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex`.
- Review: `EqQ[c, Multiply[Power[a, 2], d]]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.64).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[c, Multiply[Power[a, 2], d]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[And[IntegerQ[Multiply[2, p]], IntegerQ[Add[p, Multiply[ImaginaryI, n, Power[2, -1]]]]]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[c, p], Power[x, m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, ImaginaryI, x, Power[a, -1]]], Add[p, Multiply[ImaginaryI, n, Power[2, -1]]]], Power[Add[1, Multiply[ImaginaryI, x, Power[a, -1]]], Add[p, Multiply[-1, ImaginaryI, n, Power[2, -1]]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.3.6 #69 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex`.
- Review: `EqQ[c, Multiply[Power[a, 2], d]]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.62).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[c, Multiply[Power[a, 2], d]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[And[IntegerQ[Multiply[2, p]], IntegerQ[Add[p, Multiply[ImaginaryI, n, Power[2, -1]]]]]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, ImaginaryI, x, Power[a, -1]]], Add[p, Multiply[ImaginaryI, n, Power[2, -1]]]], Power[Add[1, Multiply[ImaginaryI, x, Power[a, -1]]], Add[p, Multiply[-1, ImaginaryI, n, Power[2, -1]]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
