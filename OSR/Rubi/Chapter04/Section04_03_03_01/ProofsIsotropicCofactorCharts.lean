module

public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.StationaryTangent
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.TangentCoordinate
public import OSR.Toolkit.VariantCoverage
import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules011To013OfLinearInTan
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! A tangent coordinate avoids the singular coefficients of three printed isotropic reductions. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def isotropicCofactorWitness (c d f : ℂ) (s : String) : ℂ :=
  if s = "b" then Complex.I else if s = "c" then c else if s = "d" then d else
  if s = "f" then f else if s = "m" then 2 else if s = "n" then -2 else
  if s = "a" ∨ s = "A" ∨ s = "B" then 1 else 0

private theorem tangent_witness_near_zero (c d : ℂ) (hc : c ∈ Complex.slitPlane) :
    ∀ᶠ z in 𝓝 (0 : ℂ), Complex.cos z ≠ 0 ∧
      1 + Complex.I * Complex.tan z ∈ Complex.slitPlane ∧ c + d * Complex.tan z ∈ Complex.slitPlane := by
  have ht : ContinuousAt Complex.tan (0 : ℂ) :=
    (Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear 0 1 0 (by simp [FieldInterpretation.complex])).continuousAt.congr
      (.of_forall fun z => by simp [FieldInterpretation.complex])
  have h1 := (continuousAt_const.add (continuousAt_const.mul ht) : ContinuousAt (fun z => 1 + Complex.I * Complex.tan z) 0)
  have h2 := (continuousAt_const.add (continuousAt_const.mul ht) : ContinuousAt (fun z => c + d * Complex.tan z) 0)
  exact (Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos 0 ≠ 0)).and
    ((h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))).and
      (h2.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using hc))))

def rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted : CalculusRule :=
  { rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction with id := rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction.id ++ "AsPrinted" }

private theorem source_isotropic_6 : ∀ᶠ v in 𝓝 (0 : ℂ),
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
      rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.varyingVariables (Function.update (isotropicCofactorWitness Complex.I 1 1) "x" v) rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.body := by
  filter_upwards [tangent_witness_near_zero Complex.I 1 (by norm_num [Complex.mem_slitPlane_iff])] with z hz
  obtain ⟨hz, hleft, hright⟩ := hz
  complex_defined [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, isotropicCofactorWitness, hz, hleft]
  exact Or.inl (by simpa using hright)

/-- The tests admit a regular source where a printed constant divisor vanishes. -/
theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted_not_holds_complex : ¬ rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted) rfl (by decide)
    (isotropicCofactorWitness Complex.I 1 1) 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    complex_defined [isotropicCofactorWitness, Complex.I_sq, Complex.I_ne_zero, neg_sq]
  · exact source_isotropic_6
  · intro Φ
    complex_defined [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, isotropicCofactorWitness, Complex.tan, ComplexFunctions.sec,
      Complex.mem_slitPlane_iff, Complex.I_sq, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers]

def rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope_holds_complex : rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope, atZeroTangentSlope, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, evalWithPowers, Function.update, hf]
  · intro env t
    rfl


def isotropicCofactorChart6 : Expr :=
  (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))))

def rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate : CalculusRule :=
  tangentChart rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction isotropicCofactorChart6

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.conditions rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.body
      rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.result rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.integrals rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_true_left]
  simp only [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate, tangentChart, tangentCoordinate, isotropicCofactorChart6] at hc ht ⊢
  slope_values [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction] at hc ht ⊢
  have hf : env "f" ≠ 0 := hc
  refine ⟨(env "f")⁻¹, .of_forall fun x hx => ?_⟩
  let u := env "e" + env "f" * x
  have htan : I.tanDefined u := hx.1.1.1
  have hj := tangent_jacobian L u htan
  have hq : 1 + I.tan u ^ 2 ≠ 0 := hj ▸ inv_ne_zero (pow_ne_zero 2 (L.fn.tan_ne _ htan))
  refine ⟨?_, ⟨hq, ?_⟩, hf, rfl, ?_, ?_⟩
  · exact ⟨htan, FunctionHasDerivativeAt.tan L.fn htan rfl⟩
  · exact by tauto
  · change (env "f")⁻¹ * ((1 + I.tan u^2)⁻¹ * _ * ((1 + I.tan u^2) * env "f")) = _
    field_simp
  · exact mul_ne_zero hq hf

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_complex : rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- The tangent chart and its stationary case cover the release source. -/
theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted_covered_by_variants_complex :
    rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.CoveredByVariants [] [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, (isotropicCofactorWitness Complex.I 1 1), 0, by simp [HeadInterpretation.Admits], ?_⟩
    refine ⟨?_, source_isotropic_6⟩
    intro c hc
    simp only [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      change ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex (isotropicCofactorWitness Complex.I 1 1) _ <;>
      complex_defined [isotropicCofactorWitness, Complex.I_sq, Complex.I_ne_zero, neg_sq]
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


def rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted : CalculusRule :=
  { rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction with id := rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction.id ++ "AsPrinted" }

private theorem source_isotropic_11 : ∀ᶠ v in 𝓝 (0 : ℂ),
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
      rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.varyingVariables (Function.update (isotropicCofactorWitness 1 (-Complex.I) 1) "x" v) rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.body := by
  filter_upwards [tangent_witness_near_zero 1 (-Complex.I) (by norm_num [Complex.mem_slitPlane_iff])] with z hz
  obtain ⟨hz, hleft, hright⟩ := hz
  complex_defined [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction, isotropicCofactorWitness, hz, hleft]
  exact Or.inl (by simpa using hright)

/-- The tests admit a regular source where a printed constant divisor vanishes. -/
theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted_not_holds_complex : ¬ rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted) rfl (by decide)
    (isotropicCofactorWitness 1 (-Complex.I) 1) 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    complex_defined [isotropicCofactorWitness, Complex.I_sq, Complex.I_ne_zero, neg_sq]
  · exact source_isotropic_11
  · intro Φ
    complex_defined [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction, isotropicCofactorWitness, Complex.tan, ComplexFunctions.sec,
      Complex.mem_slitPlane_iff, Complex.I_sq, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers]

def rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope_holds_complex : rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope, atZeroTangentSlope, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction, evalWithPowers, Function.update, hf]
  · intro env t
    rfl


def isotropicCofactorChart11 : Expr :=
  (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))))

def rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate : CalculusRule :=
  tangentChart rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction isotropicCofactorChart11

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.conditions rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.body
      rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.result rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.integrals rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_true_left]
  simp only [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate, tangentChart, tangentCoordinate, isotropicCofactorChart11] at hc ht ⊢
  slope_values [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction] at hc ht ⊢
  have hf : env "f" ≠ 0 := hc
  refine ⟨(env "f")⁻¹, .of_forall fun x hx => ?_⟩
  let u := env "e" + env "f" * x
  have htan : I.tanDefined u := hx.1.1.1
  have hj := tangent_jacobian L u htan
  have hq : 1 + I.tan u ^ 2 ≠ 0 := hj ▸ inv_ne_zero (pow_ne_zero 2 (L.fn.tan_ne _ htan))
  refine ⟨?_, ⟨hq, ?_⟩, hf, rfl, ?_, ?_⟩
  · exact ⟨htan, FunctionHasDerivativeAt.tan L.fn htan rfl⟩
  · exact by tauto
  · change (env "f")⁻¹ * ((1 + I.tan u^2)⁻¹ * _ * ((1 + I.tan u^2) * env "f")) = _
    field_simp
  · exact mul_ne_zero hq hf

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_complex : rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- The tangent chart and its stationary case cover the release source. -/
theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted_covered_by_variants_complex :
    rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted.CoveredByVariants [] [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAtZeroSlope, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, (isotropicCofactorWitness 1 (-Complex.I) 1), 0, by simp [HeadInterpretation.Admits], ?_⟩
    refine ⟨?_, source_isotropic_11⟩
    intro c hc
    simp only [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionAsPrinted, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      change ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex (isotropicCofactorWitness 1 (-Complex.I) 1) _ <;>
      complex_defined [isotropicCofactorWitness, Complex.I_sq, Complex.I_ne_zero, neg_sq]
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


def rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted : CalculusRule :=
  { rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion with id := rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.id ++ "AsPrinted" }

private theorem source_isotropic_13 : ∀ᶠ v in 𝓝 (0 : ℂ),
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
      rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted.varyingVariables (Function.update (isotropicCofactorWitness 1 (-Complex.I) 0) "x" v) rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted.body := by
  refine .of_forall fun z => ?_
  complex_defined [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted, rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, isotropicCofactorWitness, Complex.one_mem_slitPlane]

/-- At opposite isotropy, the result divides by `bc + ad = 0` although the source is defined. -/
theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted_not_holds_complex : ¬ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted.HoldsForAllExponents .complex := rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_not_holds_complex

def rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAtZeroSlope_holds_complex : rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAtZeroSlope, atZeroTangentSlope, rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, evalWithPowers, Function.update, hf]
  · intro env t
    rfl


def isotropicCofactorChart13 : Expr :=
  (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))

def rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate : CalculusRule :=
  tangentChart rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion isotropicCofactorChart13

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate.conditions rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate.body
      rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate.result rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate.integrals rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_true_left]
  simp only [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate, tangentChart, tangentCoordinate, isotropicCofactorChart13] at hc ht ⊢
  slope_values [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion] at hc ht ⊢
  have hf : env "f" ≠ 0 := hc
  refine ⟨(env "f")⁻¹, .of_forall fun x hx => ?_⟩
  let u := env "e" + env "f" * x
  have htan : I.tanDefined u := hx.1.1.1
  have hj := tangent_jacobian L u htan
  have hq : 1 + I.tan u ^ 2 ≠ 0 := hj ▸ inv_ne_zero (pow_ne_zero 2 (L.fn.tan_ne _ htan))
  refine ⟨?_, ⟨hq, ?_⟩, hf, rfl, ?_, ?_⟩
  · exact ⟨htan, FunctionHasDerivativeAt.tan L.fn htan rfl⟩
  · exact by tauto
  · change (env "f")⁻¹ * ((1 + I.tan u^2)⁻¹ * _ * ((1 + I.tan u^2) * env "f")) = _
    field_simp
  · exact mul_ne_zero hq hf

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate_holds_complex : rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- The tangent chart and its stationary case cover the release source. -/
theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted_covered_by_variants_complex :
    rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted.CoveredByVariants [] [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAtZeroSlope, rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionTangentCoordinate] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, (isotropicCofactorWitness 1 (-Complex.I) 0), 0, by simp [HeadInterpretation.Admits], ?_⟩
    refine ⟨?_, source_isotropic_13⟩
    intro c hc
    simp only [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionAsPrinted, rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      change ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex (isotropicCofactorWitness 1 (-Complex.I) 0) _ <;>
      complex_defined [isotropicCofactorWitness, Complex.I_sq, Complex.I_ne_zero, neg_sq]
    intro he
    have h := congrArg Complex.re he
    norm_num at h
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
