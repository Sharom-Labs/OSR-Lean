module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_04.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = a + b x`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11, H12⟩ := hc
  obtain ⟨⟨H13, H14⟩, ⟨⟨H15, H16⟩, H17⟩, H18⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H15 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H15 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz2
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := x) (e := (k1 : 𝕜) + m) (r := P.pow x m * x ^ k1) 1 k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H18 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩, hp3.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩,
      hp3.1⟩, H18⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H18)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * q + 1 = D2 at *
  generalize eD3 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, -, Hg1, rfl, ⟨k1, hi1⟩, Hg2, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz1
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + m) (r := P.pow x m * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H15 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1 * 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H15⟩,
      mul_ne_zero (H1) (H2)⟩, mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H12)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H15)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : a * (X2⁻¹ * X3) + c * (X2 * X3) = D1 at *
  generalize eD2 : m + p * (-r + (k1 : 𝕜)) + 1 = D2 at *
  generalize eD3 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.conditions rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.body rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.result rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H14 H15
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹) 2 (-2) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) * q) (r := P.pow x m
      * P.pow x q ^ k1) 1 k1 0 H12 H14
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H17 ⊢
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by
    rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2) = (P.pow x n ^ 2
        * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
        * (1 / P.pow x q) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H14) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
          * P.pow x n ^ 2) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2 * (P.pow x q ^ 2)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
        * (P.pow x q ^ 2)⁻¹) = ((P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
        * a)) / (P.pow x q ^ 2) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H14))
  have hz2 : P.pow x q ^ (-(2
      * k1)) = ((P.pow x q ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H14) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * ((P.pow x q ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
          * (P.pow x q ^ 2)⁻¹) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
          * a) * P.pow x q ^ (-2 : ℤ) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨hp4.1, hp2.1⟩, ⟨hp2.1, hp3.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx3 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H14))
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow x (n + -1 * q) = X4 at *
  generalize P.pow x (2 * n + -1 * q) = X5 at *
  generalize X2 ^ k1 = X6 at *
  generalize (X3 ^ 2 * c + X3 * X2 * b + X2 ^ 2 * a) ^ k1 = X7 at *
  field_simp

theorem rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
