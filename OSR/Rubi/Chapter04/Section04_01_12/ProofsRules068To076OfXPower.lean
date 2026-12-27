module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting.conditions rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting.body rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting.result rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads], fun E _ => rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting.conditions rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting.body rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting.result rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.sin (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads], fun E _ => rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting.conditions rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting.body rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting.result rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads], fun E _ => rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (e * x) m * ι)) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub (-(P.pow (e * x) m * I.sin (c + d * P.pow x n))) hq1 ?_
  ring

theorem rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.heads rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.heads]) rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion (by decide) (by decide)
      (rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  ring

theorem rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.heads rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.heads]) rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion (by decide) (by decide)
      (rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

end OSR.Rubi
