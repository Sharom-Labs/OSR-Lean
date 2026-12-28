module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules005To052
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialPower
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: trinomial rewrites without rule-selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written square requires an even order; neither trinomial exponent is restricted. -/
def rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder : CalculusRule := { rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting with
  id := "integration.rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:22"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.conditions rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.body rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.result rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder, rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.cot_ne _ H8)
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.sin (d + e * x) ^ (-(2 * k1)) = ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.fn.cot_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (d + e * x) ^ k1) ^ 2 * ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * I.sin (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 : PowerHasValue P (I.cos (d + e * x)) n (P.pow (I.cos (d + e * x)) n) := ⟨H10, rfl⟩
  have hp3 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos (d + e * x)) n ^ 2)
    2 0 H10 rfl (by ring) (by simp)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hz4 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.fn.cot_ne _ H8)))
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, H12⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.cot_ne _ H8)))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_real : rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.HoldsForAllExponents .real := rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_complex : rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder, rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, hs, hc, div_pos hs hc, div_pos hc hs, hs.ne', hc.ne', Real.rpow_zero]

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder, rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'), Complex.cpow_zero,
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

/-- The written square requires an even order; neither trinomial exponent is restricted. -/
def rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder : CalculusRule := { rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting with
  id := "integration.rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:27"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.conditions rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.body rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.result rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder, rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.sin (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.cot_ne _ H8)
  have hn1 : I.cos (d + e * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * (1 / I.sin
        (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.sin (d + e * x) ^ (-(2 * k1)) = ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.fn.cot_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (d + e * x) ^ k1) ^ 2 * ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * I.sin (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 : PowerHasValue P (I.sin (d + e * x)) n (P.pow (I.sin (d + e * x)) n) := ⟨H10, rfl⟩
  have hp3 := L.shift (v := I.sin (d + e * x)) (e := 2 * n) (r := P.pow (I.sin (d + e * x)) n ^ 2)
    2 0 H10 rfl (by ring) (by simp)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero 2 hn1)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hz4 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.fn.cot_ne _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, H12⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.cot_ne _ H8)))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder_holds_real : rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.HoldsForAllExponents .real := rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder_holds_complex : rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder, rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, hs, hc, div_pos hs hc, div_pos hc hs, hs.ne', hc.ne', Real.rpow_zero]

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewritingWithEvenTrigOrder, rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'), Complex.cpow_zero,
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

/-- The written square requires an even order; neither trinomial exponent is restricted. -/
def rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder : CalculusRule := { rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting with
  id := "integration.rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:28"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.conditions rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.body rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.result rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder, rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hn1 : I.sin (d + e * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * (1 / I.cos
        (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (d + e * x) ^ (-(2 * k1)) = ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.fn.tan_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.sin (d + e * x) ^ k1) ^ 2 * ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * I.cos (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 : PowerHasValue P (I.cos (d + e * x)) n (P.pow (I.cos (d + e * x)) n) := ⟨H10, rfl⟩
  have hp3 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos (d + e * x)) n ^ 2)
    2 0 H10 rfl (by ring) (by simp)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero 2 hn1)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hz4 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.tan_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.fn.tan_ne _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, H12⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.tan_ne _ H8)))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_real : rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.HoldsForAllExponents .real := rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_complex : rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder, rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, hs, hc, div_pos hs hc, div_pos hc hs, hs.ne', hc.ne', Real.rpow_zero]

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewritingWithEvenTrigOrder, rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'), Complex.cpow_zero,
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

end

end OSR.Rubi
