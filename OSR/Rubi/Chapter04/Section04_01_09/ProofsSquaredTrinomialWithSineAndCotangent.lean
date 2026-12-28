module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules001To046
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: trinomial rewrites without rule-selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Use only the repeated-root balance and the written power scale. -/
def rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale : CalculusRule := { rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewriting with
  id := "integration.rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:18"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "p"), .ne (.var "c") (.int 0)] }

theorem rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.conditions rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.body rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.result rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale, rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, ⟨k1, rfl⟩, H5⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos
      (d + e * x)) n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H11 ⊢
  have hn2 : 2 * P.pow (I.cos (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
        (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) * ((2 * P.pow (I.cos
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow
      (I.cos (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
          (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.cos (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow (I.cos (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.cos (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.cos (d + e * x)) n = (2 * P.pow (I.cos
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_real : rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.HoldsForAllExponents .real := rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_complex : rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale, rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, hs, hc, div_pos hs hc, div_pos hc hs, hs.ne', hc.ne', Real.rpow_zero]

theorem rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale, rubi04_01_09Rule028CotPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'), Complex.cpow_zero,
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

/-- Use only the repeated-root balance and the written power scale. -/
def rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale : CalculusRule := { rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewriting with
  id := "integration.rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:23"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "p"), .ne (.var "c") (.int 0)] }

theorem rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.conditions rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.body rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.result rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale, rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, ⟨k1, rfl⟩, H5⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := I.sin (d + e * x)) (e := 2 * n) (r := P.pow (I.sin
      (d + e * x)) n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H11 ⊢
  have hn2 : 2 * P.pow (I.sin (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
        (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) * ((2 * P.pow (I.sin
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow
      (I.sin (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
          (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.sin (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow (I.sin (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.sin (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.sin (d + e * x)) n = (2 * P.pow (I.sin
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale_holds_real : rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.HoldsForAllExponents .real := rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale_holds_complex : rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale, rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, hs, hc, div_pos hs hc, div_pos hc hs, hs.ne', hc.ne', Real.rpow_zero]

theorem rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewritingWithWrittenScale, rubi04_01_09Rule037CotPowerTimesPowerOfTrinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'), Complex.cpow_zero,
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

/-- Use only the repeated-root balance and the written power scale. -/
def rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale : CalculusRule := { rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewriting with
  id := "integration.rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:24"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "p"), .ne (.var "c") (.int 0)] }

theorem rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.conditions rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.body rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.result rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale, rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, ⟨k1, rfl⟩, H5⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos
      (d + e * x)) n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H11 ⊢
  have hn2 : 2 * P.pow (I.cos (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
        (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) * ((2 * P.pow (I.cos
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow
      (I.cos (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
          (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.cos (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow (I.cos (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.cos (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.cos (d + e * x)) n = (2 * P.pow (I.cos
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_real : rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.HoldsForAllExponents .real := rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_complex : rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale, rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, hs, hc, div_pos hs hc, div_pos hc hs, hs.ne', hc.ne', Real.rpow_zero]

theorem rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then 1 else 0
    (∀ c ∈ rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewritingWithWrittenScale, rubi04_01_09Rule038TanPowerTimesPowerOfTrinomialInCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'), Complex.cpow_zero,
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

end

end OSR.Rubi
