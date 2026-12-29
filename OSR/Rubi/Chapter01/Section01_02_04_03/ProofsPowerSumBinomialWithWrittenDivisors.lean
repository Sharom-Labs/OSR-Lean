module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_03.StatedRules001To012
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Power-sum formulas with their written divisor and branch conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The integer-power normalization works regardless of the sign of the order difference. -/
def rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign : CalculusRule :=
  { rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:1"
    conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
      .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .int (.var "p") ] }

private theorem rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign.conditions rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign.body rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign.result rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign, rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, k1, rfl⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H12 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹) 2 (-2) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) * q) (r := P.pow x q ^ k1) k1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H15 ⊢
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H12)
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by
    rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2) = (P.pow x n ^ 2
        * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
        * (1 / P.pow x q) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
          * P.pow x n ^ 2) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2 * (P.pow x q ^ 2)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
        * (P.pow x q ^ 2)⁻¹) = ((P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
        * a)) / (P.pow x q ^ 2) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H12))
  have hz2 : P.pow x q ^ (-(2
      * k1)) = ((P.pow x q ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H12) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * ((P.pow x q ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
          * (P.pow x q ^ 2)⁻¹) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
          * a) * P.pow x q ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨hp4.1, hp2.1⟩, ⟨hp2.1, hp3.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H13)
  have hx3 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H12))
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (n + -1 * q) = X3 at *
  generalize P.pow x (2 * n + -1 * q) = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize (X2 ^ 2 * c + X2 * X1 * b + X1 ^ 2 * a) ^ k1 = X6 at *
  field_simp

theorem rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign_holds_real : rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign.HoldsForAllExponents .real := rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign_holds_complex : rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewritingAtEitherOrderSign_holds_of_laws InterpretationLaws.complex

/-- Lowering the power uses exactly the displayed scalar divisors. -/
def rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:3"
    conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
      .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
      .ne (.var "c") (.int 0) ] }

private theorem rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, H2, H3, H11⟩ := hc
  obtain ⟨H13, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H14 H15
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1) (r := P.pow x n * (P.pow x q)⁻¹
      * x⁻¹) 1 (-1) (-1) H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2
      * x⁻¹) (-1) 2 (-1) H14 H15
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H17 ⊢
  have hp7 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2))⁻¹) 1 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2))⁻¹) 1 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2]
  refine ⟨⟨⟨H14, hp1.1⟩, ⟨⟨H14, H15⟩, hp2.1⟩, hp8.1⟩, ⟨⟨⟨hp1.1, ⟨⟨H14, H15⟩, hp2.1⟩, H17⟩,
      mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx3 : a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H17)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2)) p = X3 at *
  generalize eD1 : a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2) = D1 at *
  generalize eD2 : p * (2 * n + -1 * q) + 1 = D2 at *
  generalize eD3 : p * q + (n + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The binomial specialization has the same two order divisors. -/
def rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:7"
    conditions := [.eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0) ] }

private theorem rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "c" = c,
      env "j" = j, env "p" = p at *
  obtain ⟨rfl, H1, H2⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := q + r + -1 * q) (r := P.pow x r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := q + r + -1 * q + -1) (r := P.pow x r * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := 2 * (q + r) + -1 * q + -1) (r := P.pow x (2 * (q + r) + -1
      * q) * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + -1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) (e := p + -1
      * 1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨H11, hp1.1⟩, ⟨H11, H12⟩, hp6.1⟩, ⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, mul_ne_zero (H1) (H2)⟩,
      mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x r = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x (2 * (q + r) + -1 * q) = X3 at *
  generalize P.pow (a * X2 + c * X3) p = X4 at *
  generalize eD1 : a * X2 + c * X3 = D1 at *
  generalize eD2 : p * (2 * (q + r) + -1 * q) + 1 = D2 at *
  generalize eD3 : p * q + (q + r + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- An upward power shift needs only the scalar divisor in the result. -/
def rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:4"
    conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
      .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0) ] }

private theorem rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, hcD⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H12 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * q + 1) (r := (P.pow x q)⁻¹ * x) (-1) 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -1 * q + 1 + -1) (r := (P.pow x q)⁻¹) (-1) 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1) (r := P.pow x n * (P.pow x q)⁻¹
      * x⁻¹) 1 (-1) (-1) H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2
      * x⁻¹) (-1) 2 (-1) H12 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := -1 * q) (r := (P.pow x q)⁻¹) (-1) 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H15 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn4 : a * (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    exact hcD
  have hn5 := right_ne_zero_of_mul (left_ne_zero_of_mul hn4)
  have hΔ := right_ne_zero_of_mul hn4
  have har := left_ne_zero_of_mul (left_ne_zero_of_mul hn4)
  have hr := right_ne_zero_of_mul har
  have ha := left_ne_zero_of_mul har
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨⟨H12, H13⟩, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp1.1⟩, ⟨⟨H12, H13⟩, hp2.1⟩,
      hp10.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2)) p = X3 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- An upward power shift needs only the scalar divisor in the result. -/
def rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:8"
    conditions := [.eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.int 2)) (.app2 .mul (.var "a") (.var "c"))) (.int 0) ] }

private theorem rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "c" = c,
      env "j" = j, env "p" = p at *
  obtain ⟨rfl, hcD⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * q + 1) (r := (P.pow x q)⁻¹ * x) (-1) 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := q + r + -1 * q) (r := P.pow x r) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * q + 1 + -1) (r := (P.pow x q)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := q + r + -1 * q + -1) (r := P.pow x r * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (q + r) + -1 * q + -1) (r := P.pow x (2 * (q + r) + -1
      * q) * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := -1 * q) (r := (P.pow x q)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hp8 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + 1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  have hn2 : a * (q + r + -1 * q) * (p + 1) * 2 * a * c ≠ 0 := by
    simpa only [mul_assoc] using hcD
  have hac := right_ne_zero_of_mul hcD
  have ha := left_ne_zero_of_mul hac
  have hc := right_ne_zero_of_mul hac
  have hr := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hcD)))
  have hp := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hcD))
  refine ⟨⟨⟨hp7.1, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x r = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x (2 * (q + r) + -1 * q) = X3 at *
  generalize P.pow (a * X2 + c * X3) p = X4 at *
  generalize eD1 : q + r + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
