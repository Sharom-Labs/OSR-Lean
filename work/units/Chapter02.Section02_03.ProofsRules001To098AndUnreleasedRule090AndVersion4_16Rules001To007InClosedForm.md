# Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm: 2.3 Miscellaneous exponentials

File: `OSR/Rubi/Chapter02/Section02_03/ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 2.3 #8 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))), .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))), .ne (.var "n") (.int (-1)), .ne (.var "v1") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #7, `OSR.Rubi.rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (same family).
  Reason: It can also hold where RUBI's equations do not, if some parameters are 0.

```
pattern:    Int[Multiply[Power[x_, m.], Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, d, e, f, g, h, m, n}, x], LinearQ[v, x], EqQ[Multiply[e, Add[m, 1]], Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, Power[x, Add[m, 1]], Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

### 2.3 #7 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))), .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))), .ne (.var "n") (.int (-1)), .ne (.var "v1") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #6, `OSR.Rubi.rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (same family).
  Reason: It can also hold where RUBI's equations do not, if some parameters are 0.

```
pattern:    Int[Multiply[Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, d, e, f, g, h, n}, x], LinearQ[v, x], EqQ[e, Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, x, Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

### 2.3 #7 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.int 0), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "e")) (.app1 .ln (.var "F")))) (.int 0), .ne (.var "n") (.int (-1))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.71).

```
pattern:    Int[Multiply[Power[x_, m.], Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[e, Add[m, 1]], Multiply[-1, f, h, Add[n, 1]]], 0], EqQ[Add[Multiply[g, h, Add[n, 1]], Multiply[-1, b, c, e, Log[F]]], 0], NeQ[n, -1]}
result:     Multiply[e, Power[x, Add[m, 1]], Power[F, Multiply[c, Add[a, Multiply[b, x]]]], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

### 2.3 #6 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.int 0), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "e")) (.app1 .ln (.var "F")))) (.int 0), .ne (.var "n") (.int (-1))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.67).

```
pattern:    Int[Multiply[Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, h, n}, x], EqQ[Add[e, Multiply[-1, f, h, Add[n, 1]]], 0], EqQ[Add[Multiply[g, h, Add[n, 1]], Multiply[-1, b, c, e, Log[F]]], 0], NeQ[n, -1]}
result:     Multiply[e, x, Power[F, Multiply[c, Add[a, Multiply[b, x]]]], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

### 2.3 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real`.
- Review: `Lean statement's conditions: [.eq (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))), .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))), .ne (.var "n") (.int (-1)), .ne (.var "v1") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, d, e, f, g, h, m, n}, x], LinearQ[v, x], EqQ[Multiply[e, Add[m, 1]], Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, Power[x, Add[m, 1]], Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

### 2.3 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm`. Current proof: `OSR.Rubi.rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real`.
- Review: `Lean statement's conditions: [.eq (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))), .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))), .ne (.var "n") (.int (-1)), .ne (.var "v1") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: It can also hold where RUBI's equations do not, if some parameters are 0.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.61).

```
pattern:    Int[Multiply[Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, d, e, f, g, h, n}, x], LinearQ[v, x], EqQ[e, Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, x, Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```
