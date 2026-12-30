module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.Toolkit.ConstantPrimitive
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Singular written divisors in the linear sine reduction -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample {K : Type} [Ring K] (v : String) : K :=
  if v = "e" then 0 else if v = "p" then -1 else 1

local macro "defined_at_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, sample, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Real.rpow_neg_one, Real.rpow_two, Complex.cpow_neg_one, Complex.cpow_two])
/-- The reduction with the Rubi order and coefficient selectors. -/
def rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted : CalculusRule :=
  { rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction with
    id := "integration.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted"
    conditions := [.or (.int (.app2 .mul (.int 2) (.var "p")))
      (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0))] }

/-- At the regular source point `x=0`, `p=-1` makes the written divisor vanish. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted_not_holds_real : ¬ rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      defined_at_sample [show ∃ j : ℤ, (-2 : ℝ) = ↑j from ⟨-2, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 := Real.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hc] with x hx
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, hx,
      show ∃ j : ℤ, (-1 : ℝ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction]

/-- At the regular source point `x=0`, `p=-1` makes the written divisor vanish. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted_not_holds_complex : ¬ rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      defined_at_sample [show ∃ j : ℤ, (-2 : ℂ) = ↑j from ⟨-2, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 := Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hc] with x hx
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, hx,
      show ∃ j : ℤ, (-1 : ℂ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction]

/-- For `f=0` the source is constant, even though the printed divisor vanishes. -/
def rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase : CalculusRule := { rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted with
  id := "integration.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase"
  shape := .antideriv
  conditions := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.conditions ++ [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.body
  integrals := [] }

/-- Multiplying the constant source by `x` integrates the case `f=0` wherever it has a value. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase_holds_real : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, HasValueOffCuts, DefinedWithPowers,
      evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
        HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, evalWithPowers, Function.update, FieldInterpretation.real, hz]
  · intro env t
    rfl

/-- Multiplying the constant source by `x` integrates the case `f=0` wherever it has a value. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase_holds_complex : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, HasValueOffCuts, DefinedWithPowers,
      evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
        HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, evalWithPowers, Function.update, FieldInterpretation.complex, hz]
  · intro env t
    rfl

local macro "coverage_at_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [CoverageReading.real, CoverageReading.complex, PowerExtension.realWithHeads, PowerExtension.complexWithHeads,
    FieldInterpretation.withHeadInterpretation,$ts,*, sample, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Real.rpow_neg_one, Real.rpow_two, Complex.cpow_neg_one, Complex.cpow_two])

/-- Rational half-angle substitution without splitting any source power base. -/
def rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction (fun c s =>
      .app2 .mul (.pow (.app2 .mul (.var "g") c) (.var "p"))
        (.app2 .add (.var "a") (.app2 .mul (.var "b") s))) with
    id := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction.id ++ "WithHalfAngleSubstitution" }

private theorem cosine_with_affine_sine_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution.conditions
      rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution.body
      rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution.result
      rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution.integrals
      rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution, rationalHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hC : I.cos (e+f*x) ≠ 0 := right_ne_zero_of_mul
    (L.pow.ne_zero _ _ hx)
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨hQ, hx⟩, hQ⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp

/-- The rational chart preserves the source power bases over the reals. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution_holds_real : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution.HoldsForAllExponents .real :=
  cosine_with_affine_sine_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

/-- The same chart works on complex power domains without distributing either power. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution_holds_complex :
    rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  cosine_with_affine_sine_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex


private theorem cosine_source_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted sample 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      coverage_at_sample [show ∃ j : ℤ, (-2 : ℝ) = ↑j from ⟨-2, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 := Real.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hc] with x hx
    coverage_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, hx,
      show ∃ j : ℤ, (-1 : ℝ) = ↑j from ⟨-1, by norm_num⟩]

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted_covered_by_variants_real :
    rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.CoveredByVariants [] [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real [] (by simp [AllHeadsHaveMeaning])
    exact ⟨E, sample, 0, hE, cosine_source_real E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact h.1 c hc
      · simp [CoverageReading.real, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, DefinedWithPowers, evalWithPowers, hf]
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.real, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]

private theorem cosine_source_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted sample 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      coverage_at_sample [show ∃ j : ℤ, (-2 : ℂ) = ↑j from ⟨-2, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 := Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hc] with x hx
    coverage_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, hx,
      show ∃ j : ℤ, (-1 : ℂ) = ↑j from ⟨-1, by norm_num⟩]

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted_covered_by_variants_complex :
    rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.CoveredByVariants [] [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionWithHalfAngleSubstitution] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex [] (by simp [AllHeadsHaveMeaning])
    exact ⟨E, sample, 0, hE, cosine_source_complex E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact h.1 c hc
      · simp [CoverageReading.complex, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, DefinedWithPowers, evalWithPowers, hf]
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.complex, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]


end OSR.Rubi
