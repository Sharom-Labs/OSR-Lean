# Chapter01.Section01_04_01.ProofsPolynomialSubstitution: 1.4.1 Algebraic function simplification

File: `OSR/Rubi/Chapter01/Section01_04_01/ProofsPolynomialSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.4.1 #28 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []), .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))), .pred ⟨"osr1", "identity"⟩ "x" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []))])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "x")]))), (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.fn "Qr" (.args [(.var "x")])))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Qr is this multiple of the derivative of Pq.
- Closest exact range: 1.2.1.1 #8, `OSR.Rubi.rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.54).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Qr_, Power[Add[a., Multiply[b., Power[Pq_, n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, n, p}, x], PolyQ[Pq, x], PolyQ[Qr, x]}
result:     With[{Set[q, Expon[Pq, x]], Set[r, Expon[Qr, x]]}, Condition[Star[Multiply[Coeff[Qr, x, r], Power[Multiply[q, Coeff[Pq, x, q]], -1]], Subst[Int[Power[Add[a, Multiply[b, Power[x, n]]], p], x], x, Pq]], And[EqQ[r, Add[q, Multiply[-1, 1]]], EqQ[Multiply[Coeff[Qr, x, r], D[Pq, x]], Multiply[q, Coeff[Pq, x, q], Qr]]]]]
```

### 1.4.1 #29 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []), .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))), .pred ⟨"osr1", "identity"⟩ "x" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []))])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "x")]))), (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.fn "Qr" (.args [(.var "x")])))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Qr is this multiple of the derivative of Pq.
- Closest exact range: 1.1.3.3 #17, `OSR.Rubi.rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules017To022` (similarity 0.53).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs n < 0 as well; integration.rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate states that.

```
pattern:    Int[Multiply[Qr_, Power[Add[a., Multiply[b., Power[Pq_, n.]], Multiply[c., Power[Pq_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, x], PolyQ[Qr, x]}
result:     Module[{Set[q, Expon[Pq, x]], Set[r, Expon[Qr, x]]}, Condition[Star[Multiply[Coeff[Qr, x, r], Power[Multiply[q, Coeff[Pq, x, q]], -1]], Subst[Int[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], x], x, Pq]], And[EqQ[r, Add[q, Multiply[-1, 1]]], EqQ[Multiply[Coeff[Qr, x, r], D[Pq, x]], Multiply[q, Coeff[Pq, x, q], Qr]]]]]
```

### 1.4.1 #28 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []), .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))), .pred ⟨"osr1", "identity"⟩ "x" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []))])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "x")]))), (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.fn "Qr" (.args [(.var "x")])))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Qr is this multiple of the derivative of Pq.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.47).

```
pattern:    Int[Multiply[Qr_, Power[Add[a., Multiply[b., Power[Pq_, n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, n, p}, x], PolyQ[Pq, x], PolyQ[Qr, x]}
result:     With[{Set[q, Expon[Pq, x]], Set[r, Expon[Qr, x]]}, Condition[Star[Multiply[Coeff[Qr, x, r], Power[Multiply[q, Coeff[Pq, x, q]], -1]], Subst[Int[Power[Add[a, Multiply[b, Power[x, n]]], p], x], x, Pq]], And[EqQ[r, Add[q, Multiply[-1, 1]]], EqQ[Multiply[Coeff[Qr, x, r], D[Pq, x]], Multiply[q, Coeff[Pq, x, q], Qr]]]]]
```

### 1.4.1 #29 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []), .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))), .pred ⟨"osr1", "identity"⟩ "x" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qr" (.args [(.var "x")]))]) (.args []))])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "x")]))), (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.fn "Qr" (.args [(.var "x")])))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Qr is this multiple of the derivative of Pq.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.46).

```
pattern:    Int[Multiply[Qr_, Power[Add[a., Multiply[b., Power[Pq_, n.]], Multiply[c., Power[Pq_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, x], PolyQ[Qr, x]}
result:     Module[{Set[q, Expon[Pq, x]], Set[r, Expon[Qr, x]]}, Condition[Star[Multiply[Coeff[Qr, x, r], Power[Multiply[q, Coeff[Pq, x, q]], -1]], Subst[Int[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], x], x, Pq]], And[EqQ[r, Add[q, Multiply[-1, 1]]], EqQ[Multiply[Coeff[Qr, x, r], D[Pq, x]], Multiply[q, Coeff[Pq, x, q], Qr]]]]]
```
