module

public import OSR.Rubi.Chapter04.Section04_05_01_03.ProofsRules001To007OfPowerOfLinearInCscAndCosPower
public import OSR.Toolkit.ZeroPowerIdentity
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.ZeroPowerFactor

@[expose] public section

/-! # The secant-square primitive after dropping a zero-order factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem cos_ne_of_secant_square_source (L : InterpretationLaws I P) {env : String → K} {v : K}
    (hv : DefinedWithPowers I P (Function.update env "x" v) rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction.body) :
    I.cos (env "e" + env "f" * v) ≠ 0 := by
  replace hv := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  slope_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction] at hv
  exact fun h => hv.2 (by simp [h])

/-- At zero order, integrate secant squared with a affine argument. -/
def rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine : CalculusRule :=
  { rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction with
    id := "integration.rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine"
    shape := .antideriv
    conditions := [.eq (.var "m") (.int 0), .ne (.var "f") (.int 0)]
    result := (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "f") (.int (-1))))
    integrals := []
    description := "Secant-square primitive at zero order" }

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine_holds_of_laws (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine.conditions rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine.body rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine.result := by
  intro env conditions t source
  simp only [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at conditions
  have hm : env "m" = 0 := by simpa only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_zero, true_and] using conditions.1.2.2
  have hf : env "f" ≠ 0 := by simpa only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_zero, true_and] using conditions.2.2.2
  refine ⟨?_, ?_⟩
  · filter_upwards [source] with v hv
    have hc := cos_ne_of_secant_square_source L hv
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    slope_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine]
    exact ⟨L.fn.tan_of _ hc, by simp [hf]⟩
  · have hc := cos_ne_of_secant_square_source L source.self_of_nhds
    simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    slope_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine]
    slope_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction]
    rw [L.pow_eq_one_of_zero_order hm, one_mul]
    have hl : HasDerivAt (fun v : K => env "e" + env "f" * v) (env "f") t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    refine ((hasDerivAt_fieldInterpretation_tan L.fn hc).comp t hl |>.mul_const (env "f")⁻¹).congr_deriv ?_
    rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine_holds_real : rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine.HoldsForAllExponents .real :=
  rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine_holds_complex : rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine.HoldsForAllExponents .complex :=
  rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine_holds_of_laws InterpretationLaws.complex

/-- At zero order, integrate secant squared with a constant argument. -/
def rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant : CalculusRule :=
  { rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction with
    id := "integration.rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant"
    shape := .antideriv
    conditions := [.eq (.var "m") (.int 0), .eq (.var "f") (.int 0)]
    result := (.app2 .mul (.var "x") (.pow (.pow (.app1 .cos (.var "e")) (.int 2)) (.int (-1))))
    integrals := []
    description := "Secant-square primitive at zero order" }

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant_holds_of_laws (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant.conditions rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant.body rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant.result := by
  intro env conditions t source
  simp only [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at conditions
  have hm : env "m" = 0 := by simpa only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_zero, true_and] using conditions.1.2.2
  have hf : env "f" = 0 := by simpa only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_zero, true_and] using conditions.2.2.2
  refine ⟨?_, ?_⟩
  · filter_upwards [source] with v hv
    have hc := cos_ne_of_secant_square_source L hv
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    slope_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant]
    rw [hf, zero_mul, add_zero] at hc
    exact pow_ne_zero 2 hc
  · simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    slope_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant]
    slope_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction]
    rw [L.pow_eq_one_of_zero_order hm, one_mul]
    rw [hf, zero_mul, add_zero]
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const ((I.cos (env "e") ^ 2)⁻¹)

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant_holds_real : rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant.HoldsForAllExponents .real :=
  rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant_holds_complex : rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant.HoldsForAllExponents .complex :=
  rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant_holds_of_laws InterpretationLaws.complex

end

noncomputable def zeroOrderSecantSample (f : ℝ) : String → ℝ
  | "m" => 0
  | "a" => 2
  | "e" => Real.pi / 4
  | "f" => f
  | _ => 1

private theorem zero_order_secant_source_near (E : HeadInterpretation ℝ) (f : ℝ) :
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update (zeroOrderSecantSample f) "x" x) rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction.body := by
  have h0 : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hsin : ContinuousAt (fun x : ℝ => Real.sin (Real.pi / 4 + f * x)) 0 := by fun_prop
  have hcos : ContinuousAt (fun x : ℝ => Real.cos (Real.pi / 4 + f * x)) 0 := by fun_prop
  have hs := continuousAt_const.eventually_lt hsin (show (0 : ℝ) < Real.sin (Real.pi / 4 + f * 0) by
    simpa only [mul_zero, add_zero, Real.sin_pi_div_four] using h0)
  have hc := continuousAt_const.eventually_lt hcos (show (0 : ℝ) < Real.cos (Real.pi / 4 + f * 0) by
    simpa only [mul_zero, add_zero, Real.cos_pi_div_four] using h0)
  filter_upwards [hs, hc] with x hx hy
  zero_power_real_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction, rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction, zeroOrderSecantSample]
  have hp : 0 < RealFunctions.csc (Real.pi / 4 + f * x) := by
    rw [RealFunctions.csc]
    positivity
  exact ⟨⟨hx.ne', Or.inl (by positivity)⟩, Or.inl hy.ne'⟩

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine_instance :
    ZeroPowerRealPoint rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionNondegenerate (zeroOrderSecantSample 1) 0 := by
  intro E
  refine ⟨?_, zero_order_secant_source_near E 1, ?_⟩ <;>
    zero_power_real_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerAffine, rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionNondegenerate, zeroOrderSecantSample]

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant_instance :
    ZeroPowerRealPoint rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionNondegenerate (zeroOrderSecantSample 0) 0 := by
  intro E
  refine ⟨?_, zero_order_secant_source_near E 0, ?_⟩ <;>
    zero_power_real_values [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionZeroPowerConstant, rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionNondegenerate, zeroOrderSecantSample]

end OSR.Rubi
