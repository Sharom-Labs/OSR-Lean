module

public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule045XPowerTimesPowerOfSinOfBinomialReduction
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule046XPowerTimesPowerOfCosOfBinomialReduction
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Resonant lowering of trigonometric powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the resonance and the divisors, not the direction of the exponent shift. -/
def rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate with
  id := "integration.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)] }

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.conditions
      rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.result
      rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hn1 := pow_ne_zero 2 hn4
  have hn2 := pow_ne_zero 2 hn5
  have hn3 := pow_ne_zero 2 hn6
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, hpos, ne_of_gt hpos]

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, hpos, ne_of_gt hpos]
  have h : 0 < (Complex.sin 1).re := by
    rw [← Complex.ofReal_one, Complex.sin_ofReal_re]; exact hpos
  tauto

/-- Keep the resonance and the divisors, not the direction of the exponent shift. -/
def rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate with
  id := "integration.rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:44"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)] }

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.conditions
      rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.result
      rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hn1 := pow_ne_zero 2 hn4
  have hn2 := pow_ne_zero 2 hn5
  have hn3 := pow_ne_zero 2 hn6
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    ((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  have hpos := Real.cos_one_pos
  norm_num [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, hpos, ne_of_gt hpos]

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  have hpos := Real.cos_one_pos
  norm_num [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, hpos, ne_of_gt hpos]
  have h : 0 < (Complex.cos 1).re := by
    rw [← Complex.ofReal_one, Complex.cos_ofReal_re]; exact hpos
  tauto

end OSR.Rubi
