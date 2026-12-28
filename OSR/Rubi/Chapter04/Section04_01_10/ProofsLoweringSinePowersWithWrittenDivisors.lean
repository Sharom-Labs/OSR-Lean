module

public import OSR.Rubi.Chapter04.Section04_01_10.ProofsRule015LinearTimesSinPowerReduction
public import OSR.Rubi.Chapter04.Section04_01_10.ProofsRule016LinearPowerTimesSinPowerReduction
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep only the written scalar divisors of this sine recurrence. -/
def rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate with
  id := "integration.rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:15"
  conditions := [.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)] }

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors.conditions
      rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors.body rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors.result
      rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_add
    ((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_b : b ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_holds_real : rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["b", "c", "d", "e", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, hs]

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["b", "c", "d", "e", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
    exact Complex.ofReal_mem_slitPlane.2 hs
  norm_num [rubi04_01_10Rule015LinearTimesSinPowerReductionWithWrittenDivisors, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, hc, Complex.one_mem_slitPlane]

/-- Keep only the written scalar divisors of this sine recurrence. -/
def rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate with
  id := "integration.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:16"
  conditions := [.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)] }

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors.conditions
      rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors.body rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors.result
      rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp4 : P.pow (c + d * t) (m + (-2)) = P.pow (c + d * t) m / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) (m + (-2)) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_holds_real : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["b", "c", "d", "e", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, hs]

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["b", "c", "d", "e", "f", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
    exact Complex.ofReal_mem_slitPlane.2 hs
  norm_num [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionWithWrittenDivisors, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, hc, Complex.one_mem_slitPlane]

end OSR.Rubi
