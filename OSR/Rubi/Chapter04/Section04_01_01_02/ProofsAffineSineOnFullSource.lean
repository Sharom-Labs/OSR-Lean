module

public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRule032
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rational half-angle substitution without splitting either powered base. -/
def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm (fun c s =>
      .app2 .mul (.pow (.app2 .mul (.var "g") c) (.var "p"))
        (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.var "m"))) with
    id := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.id ++ "WithHalfAngleSubstitution" }

private theorem cosine_with_affine_sine_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution.conditions
      rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution.body
      rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution.result
      rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution.integrals
      rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution, rationalHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p, env "m" = m at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hC : I.cos (e+f*x) ≠ 0 := right_ne_zero_of_mul
    (L.pow.ne_zero _ _ hx.1)
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨hQ, hx.1⟩, hQ, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp

/-- The rational chart preserves both power bases over the reals. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution_holds_real : rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution.HoldsForAllExponents .real :=
  cosine_with_affine_sine_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

/-- The same chart works on complex power domains without distributing either power. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution_holds_complex :
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  cosine_with_affine_sine_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex


/-- A zero slope leaves both powered factors constant on the original source. -/
def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm with
    id := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.body }

/-- The selector includes the squared scales' inequality and `m+p+1=0`. -/
def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm with
    id := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.conditions.take 2 }

noncomputable def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.heads

private def affineSineResonanceSample {K : Type} [Ring K] (s : String) : K :=
  if s = "m" then -1 else if s = "a" then 2 else if s = "e" ∨ s = "p" then 0 else 1

theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, evalWithPowers, Function.update]

private theorem affine_sine_resonance_source_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted affineSineResonanceSample 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [CoverageReading.real, CoverageReading.complex, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, affineSineResonanceSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.args, intValue?_eq_some_iff, Function.update]
  · have hC : Continuous (fun v : ℝ => Real.cos v) := by fun_prop
    have hS : Continuous (fun v : ℝ => 2 + Real.sin v) := by fun_prop
    have hc : 0 < Real.cos (0 : ℝ) := by simp [Complex.mem_slitPlane_iff]
    have hs : 0 < 2 + Real.sin (0 : ℝ) := by norm_num [Complex.mem_slitPlane_iff]
    filter_upwards [hC.continuousAt.eventually (lt_mem_nhds hc), hS.continuousAt.eventually (lt_mem_nhds hs)] with v hv hw
    norm_num [CoverageReading.real, CoverageReading.complex, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, affineSineResonanceSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.args, intValue?_eq_some_iff, Function.update, hv, hw]

/-- At `a=2, b=f=g=1, e=p=x=0, m=-1`, the source is regular but `m+1` is zero. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  change rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.HoldsOnDomain _ _ _ _ _ at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted) rfl affineSineResonanceSample 0
    (affine_sine_resonance_source_real E).1 (affine_sine_resonance_source_real E).2 ?_ hr
  · norm_num [CoverageReading.real, CoverageReading.complex, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, affineSineResonanceSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.args, intValue?_eq_some_iff, Function.update]

theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase_holds_complex : rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .complex := by
  change rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, evalWithPowers] at hf
    simp [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, evalWithPowers, Function.update]

private theorem affine_sine_resonance_source_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted affineSineResonanceSample 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [CoverageReading.real, CoverageReading.complex, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, affineSineResonanceSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.args, intValue?_eq_some_iff, Function.update]
  · have hC : Continuous (fun v : ℂ => Complex.cos v) := by fun_prop
    have hS : Continuous (fun v : ℂ => 2 + Complex.sin v) := by fun_prop
    have hc : (Complex.cos (0 : ℂ)) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    have hs : (2 + Complex.sin (0 : ℂ)) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
    filter_upwards [hC.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hc),
      hS.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with v hv hw
    norm_num [CoverageReading.real, CoverageReading.complex, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, affineSineResonanceSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.args, intValue?_eq_some_iff, Function.update, hv, hw]
    exact ⟨.inl hv, .inl hw⟩

/-- At `a=2, b=f=g=1, e=p=x=0, m=-1`, the source is regular but `m+1` is zero. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted_not_holds_complex : ¬ rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.HoldsOnDomain _ _ _ _ _ at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted) rfl affineSineResonanceSample 0
    (affine_sine_resonance_source_complex E).1 (affine_sine_resonance_source_complex E).2 ?_ hr
  · norm_num [CoverageReading.real, CoverageReading.complex, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, affineSineResonanceSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.args, intValue?_eq_some_iff, Function.update]


/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.heads] using hypergeometric2F1_allHeadsHaveMeaning_real)
    exact ⟨E, affineSineResonanceSample, 0, hE, affine_sine_resonance_source_real E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.real, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.real, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted_covered_by_variants_complex :
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAtConstantPhase, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormWithHalfAngleSubstitution] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAsPrinted.heads, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.heads] using hypergeometric2F1_allHeadsHaveMeaning_complex)
    exact ⟨E, affineSineResonanceSample, 0, hE, affine_sine_resonance_source_complex E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.complex, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.complex, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]

end OSR.Rubi
