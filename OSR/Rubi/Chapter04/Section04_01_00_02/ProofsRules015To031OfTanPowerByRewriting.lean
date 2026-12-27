module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules015To031
public import OSR.Toolkit.MonomialPower
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting.conditions rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting.result rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.cos (e + f * x) * h)
  have hz1 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.tan_ne _ H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * I.cos (e + f * x)) ^ (-k1) = (a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹ := by
    rw [show a * I.cos (e + f * x) = a * I.cos (e + f * x) by ring, mul_zpow, hz1, hz2]
  have hp1 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (a * I.cos
      (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerHasValue P ((I.cos (e + f * x))⁻¹ * a⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (a * I.cos
      (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2); have hz1 : a ≠ 0 :=
        hn1; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := (I.cos (e + f * x))⁻¹ * a⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow
      (a * I.cos (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.cos (e + f * x) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.tan_ne _ H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * I.cos (e + f * x)) ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ * ((I.cos (e + f * x) ^ k1)⁻¹ *
      (I.cos (e + f * x))⁻¹) := by
    rw [show a * I.cos (e + f * x) = a * I.cos (e + f * x) by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (a * I.cos (e + f * x)) m * ((a ^ k1)⁻¹ * a⁻¹ * ((I.cos (e + f * x) ^ k1)⁻¹ * (I.cos
      (e + f * x))⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := (I.cos (e + f * x))⁻¹ * a⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (a * I.cos (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹ * ((I.cos
      (e + f * x))⁻¹ * a⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hb3 : ((I.cos (e + f * x))⁻¹ * a⁻¹) ^ k1 = (a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹ := by
    rw [show (I.cos (e + f * x))⁻¹ * a⁻¹ = a ^ (-1 : ℤ) * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a,
          ← zpow_mul (I.cos (e + f * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2]
  have hp5 := L.shift (v := (I.cos (e + f * x))⁻¹ * a⁻¹) (e := m) (r := (P.pow (a * I.cos
      (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹ * ((a ^ k1)⁻¹ * (I.cos
      (e + f * x) ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H2, H3⟩, ⟨⟨(L.fn.sec_of _ (L.fn.tan_ne _ H2)), hn1⟩, hp5.1⟩, mul_ne_zero (inv_ne_zero
      (mul_ne_zero ((L.pow_ne H1)) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero
      ((zpow_ne_zero k1 (L.fn.tan_ne _ H2))))))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1)))
      (inv_ne_zero ((zpow_ne_zero k1 (L.fn.tan_ne _ H2)))))⟩, ⟨⟨hp1.1, ⟨(L.fn.sec_of _
      (L.fn.tan_ne _ H2)), hn1⟩, hp2.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _
      (L.fn.tan_ne _ H2)) rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a * I.cos (e + f * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.tan_ne _ H2))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * (X2 * X1⁻¹)) n = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting.heads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting.heads], fun E _ => rubi04_01_00_02Rule015CosPowerTimesTanPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting.conditions rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting.result rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * (I.sin (e + f * x))⁻¹) ^ (-k1) = (a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (a *
      (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerHasValue P (I.sin (e + f * x) * a⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (a * (I.sin
      (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : a ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * a⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow (a *
      (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.csc_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz2, hz3]
  have hp3 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (a * (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * a⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (e + f * x) * a⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (a * (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin
      (e + f * x) * a⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : (I.sin (e + f * x) * a⁻¹) ^ k1 = I.sin (e + f * x) ^ k1 * (a ^ k1)⁻¹ := by
    rw [show I.sin (e + f * x) * a⁻¹ = I.sin (e + f * x) * a ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a, show
          (-1 : ℤ) * k1 = -k1 by ring, hz1]
  have hp5 := L.shift (v := I.sin (e + f * x) * a⁻¹) (e := m) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin (e + f * x) ^ k1 *
      (a ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, ⟨hn1, hp5.1⟩, mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))))))
      (mul_ne_zero ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))) (inv_ne_zero ((zpow_ne_zero k1 hn1))))⟩,
      ⟨⟨⟨H1, hp1.1⟩, hn1, hp2.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) m = X3 at *
  generalize P.pow (b * (X1 * X2⁻¹)) n = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting.heads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting.heads], fun E _ => rubi04_01_00_02Rule031CscPowerTimesTanPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
