module

public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules011To027
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! The secant–tangent reduction has a pole at the resonant order `m + 2*n = 0`. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def secantTangentResonanceSample (s : String) : ℂ :=
  if s = "b" then Complex.I else if s = "m" then 4 else if s = "n" then -2 else
  if s = "a" ∨ s = "d" ∨ s = "f" then 1 else 0

/-- The written tests do not rule out resonance. -/
def rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted : CalculusRule := { rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction with id := rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction.id ++ "AsPrinted" }

private theorem resonance_selectors : ∀ c ∈ rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted.conditions,
    ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex secantTangentResonanceSample c := by
  intro c hc
  simp only [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    complex_defined [secantTangentResonanceSample, Complex.I_sq, Complex.I_ne_zero]

private theorem resonance_source : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
      rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted.varyingVariables (Function.update secantTangentResonanceSample "x" z) rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted.body := by
  have hc : ContinuousAt Complex.cos (0 : ℂ) := Complex.continuous_cos.continuousAt
  have ht : ContinuousAt Complex.tan (0 : ℂ) :=
    (Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear 0 1 0 (by simp [FieldInterpretation.complex])).continuousAt.congr
      (.of_forall fun z => by simp [FieldInterpretation.complex])
  have hs : ContinuousAt ComplexFunctions.sec (0 : ℂ) := by
    refine (hc.inv₀ (by simp : Complex.cos 0 ≠ 0)).congr (.of_forall fun z => ?_)
    change (Complex.cos z)⁻¹ = ComplexFunctions.sec z
    simp [ComplexFunctions.sec]
  have ha := (continuousAt_const.add (continuousAt_const.mul ht) : ContinuousAt (fun z => 1 + Complex.I * Complex.tan z) 0)
  filter_upwards [hc.eventually_ne (by simp : Complex.cos 0 ≠ 0),
    hs.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [ComplexFunctions.sec])),
    ha.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))] with z hz hs ha
  complex_defined [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction, secantTangentResonanceSample, hz]
  exact ⟨Or.inl hs, Or.inl ha⟩

/-- A defined source does not make the coefficient `1/(m + 2*n)` defined. -/
theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted_not_holds_complex : ¬ rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted) rfl (by decide)
    secantTangentResonanceSample 0 resonance_selectors resonance_source ?_ h
  intro Φ
  complex_defined [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction, secantTangentResonanceSample, ComplexFunctions.sec, Complex.one_mem_slitPlane]

/-- Rationalize secant and tangent without distributing either power. -/
def rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm : CalculusRule :=
  rationalHalfAngleRule rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction fun c s =>
    .app2 .mul (.pow (.app2 .mul (.var "d") (.pow c (.int (-1)))) (.var "m"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .mul s (.pow c (.int (-1)))))) (.var "n"))

private theorem secant_tangent_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm.conditions
      rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm.body
      rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm.result
      rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm.integrals
      rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm, rationalHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "m" = m, env "n" = n at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hC : I.cos (e+f*x) ≠ 0 := L.fn.sec_ne _ hx.1.1
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul, L.fn.sec_eq, L.fn.tan_eq, div_eq_mul_inv]
  simp only [L.fn.sec_eq, L.fn.tan_eq, div_eq_mul_inv] at hx
  refine ⟨hB, by tauto, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm_holds_complex :
    rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  secant_tangent_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex


/-- Every source point admits the half-angle coordinate because the written tests require `f ≠ 0`. -/
theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted_covered_by_variants_complex :
    rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionAsPrinted.CoveredByVariants [] [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm] .complex := by
  refine ⟨by simp, ?_, ⟨HeadInterpretation.none, secantTangentResonanceSample, 0, by simp [HeadInterpretation.Admits], resonance_selectors, resonance_source⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    refine ⟨rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionHalfAngleForm, by simp, ?_, h.2⟩
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact h.1 _ (List.mem_of_getElem? (i := 28) rfl)

end OSR.Rubi
