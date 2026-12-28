module

public import OSR.Rubi.Chapter04.Section04_01_10.ProofsRule001LinearPowerTimesSinReduction
public import OSR.Rubi.Chapter04.Section04_01_10.ProofsRule002LinearPowerTimesSinReduction
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep only the written scalar divisors of this sine recurrence. -/
def rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate with
  id := "integration.rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:1"
  conditions := [.ne (.var "f") (.int 0)] }

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors.conditions
      rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors.body rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors.result
      rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_holds_real : rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_holds_complex : rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["b", "c", "d", "e", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, hs]

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["b", "c", "d", "e", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
    exact Complex.ofReal_mem_slitPlane.2 hs
  norm_num [rubi04_01_10Rule001LinearPowerTimesSinReductionWithWrittenDivisors, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, hc, Complex.one_mem_slitPlane]

/-- Keep only the written scalar divisors of this sine recurrence. -/
def rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate with
  id := "integration.rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:2"
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors.conditions
      rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors.body rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors.result
      rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + 1) = P.pow (c + d * t) m * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_holds_real : rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_holds_complex : rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["b", "c", "d", "e", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, hs]

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["b", "c", "d", "e", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
    exact Complex.ofReal_mem_slitPlane.2 hs
  norm_num [rubi04_01_10Rule002LinearPowerTimesSinReductionWithWrittenDivisors, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, hc, Complex.one_mem_slitPlane]

end OSR.Rubi
