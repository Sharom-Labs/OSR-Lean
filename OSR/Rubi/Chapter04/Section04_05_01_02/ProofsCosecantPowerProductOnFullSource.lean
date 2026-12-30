module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.StationaryTangent
public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsCosecantAffineProductByMagnitude
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules077To085OfCscPower
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! Cosecant and affine cosecant powers without a cut in the introduced sine factor. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted : CalculusRule :=
  { rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting with id := rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.id ++ "AsPrinted" }

/-- The printed residual raises a negative sine to a nonintegral power, even on a defined source neighborhood. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted_not_holds_complex : ¬ rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted.HoldsForAllExponents .complex := rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting_not_holds_complex

def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAtZeroSlope_holds_complex : rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAtZeroSlope, atZeroTangentSlope, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, evalWithPowers, Function.update, hf]
  · intro env t
    rfl


/-- Rational half-angle substitution without splitting either powered base. -/
def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting (fun s =>
      let csc := .pow s (.int (-1))
      .app2 .mul (.pow (.app2 .mul (.var "d") csc) (.var "n"))
        (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") csc)) (.var "m"))) with excluded := [] }

private theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm.conditions
      rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm.body
      rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm.result
      rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm.integrals
      rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "m" = m at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := L.fn.csc_ne _ hx.1.1
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, ← L.fn.csc_eq, one_mul]
  refine ⟨hC, ⟨hQ, ⟨⟨hQ, hs⟩, hx.1.2⟩, ⟨hQ, hs⟩, hx.2.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm_holds_complex : rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted_covered_by_variants_complex :
    rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted.CoveredByVariants [] [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAtZeroSlope, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingHalfAngleForm] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℂ := fun s => if s = "e" then (Real.pi : ℂ) / 2 else
        if s = "a" ∨ s = "d" ∨ s = "n" then 1 else 0
    refine ⟨HeadInterpretation.none, env, 0, by simp [HeadInterpretation.Admits], ?_, .of_forall fun x => ?_⟩
    · intro c hc
      simp only [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        change ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex env _ <;>
        complex_defined [env]
    · change HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
        rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted.varyingVariables (Function.update env "x" x) rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted.body
      complex_defined [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, env, ComplexFunctions.csc, Complex.one_mem_slitPlane]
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


/-- The two positive residual bases are defined on every original real source neighborhood. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted_covered_by_variants_real :
    rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted.CoveredByVariants [] [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E : HeadInterpretation ℝ := .none
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "d" ∨ s = "n" then 1 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    norm_num [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAsPrinted, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, CoverageReading.SourceAt, CoverageReading.real,
      ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      RealFunctions.csc, Real.rpow_two, intValue?_eq_some_iff, env]
  · intro E _ env t ht
    exact ⟨rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude, List.mem_singleton_self _, by simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude], ht.2⟩

end OSR.Rubi
