module

public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules004To005
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.Elliptic
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! A sine radical and an affine divisor, without restrictions on the auxiliary elliptic chart. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sineAffineSample {𝕜 : Type} [Field 𝕜] (pi a : 𝕜) (s : String) : 𝕜 :=
  if s = "a" then a else if s = "f" then 0 else if s = "e" then pi / 2 else 1

/-- Retain the printed tests without the added nonvanishing restrictions. -/
def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm with
    id := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.conditions.take 3
    offCutComplex := [] }

def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.heads

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted with
    id := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.body }

private theorem sine_affine_4_source_0_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted (sineAffineSample (Real.pi : ℂ) 0) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, sineAffineSample, Complex.sin_pi_div_two, complex_sqrt_one, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, sineAffineSample, Complex.sin_pi_div_two, complex_sqrt_one, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=0, b=c=d=1, e=π/2, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted_not_holds_complex :
    ¬ rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted) rfl (sineAffineSample (Real.pi : ℂ) 0) 0
    (sine_affine_4_source_0_complex E).1 (sine_affine_4_source_0_complex E).2 ?_ hr
  norm_num [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, sineAffineSample, Complex.sin_pi_div_two, complex_sqrt_one, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm : CalculusRule :=
  rationalSineHalfAngleRule rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm (fun S =>
    let A := .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") S)) (.int 2)
    let B := .app2 .root S (.int 2)
    let C := .app2 .add (.var "c") (.app2 .mul (.var "d") S)
    .app2 .mul A (.pow (.app2 .mul B C) (.int (-1))))

private theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.conditions
      rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.body
      rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.result
      rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.integrals
      rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := by
    intro h
    have hzero : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
    apply hx.2.2
    simp [h, hzero]
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hC, by tauto, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm_holds_complex : rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase_holds_complex : rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .complex := by
  change rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, evalWithPowers] at hf
    simp [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted_covered_by_variants_complex :
    rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.heads] using ellipticE_allHeadsHaveMeaning_complex)
    exact ⟨E, (sineAffineSample (Real.pi : ℂ) 0), 0, hE, sine_affine_4_source_0_complex E⟩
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

/-- Retain the printed tests without the added nonvanishing restrictions. -/
def rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm with
    id := rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.conditions.take 3
    offCutComplex := [] }

def rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.heads

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted with
    id := rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.body }

private theorem sine_affine_5_source_0_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted (sineAffineSample Real.pi 3) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, sineAffineSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, sineAffineSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=3, b=c=d=g=1, e=π/2, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted) rfl (sineAffineSample Real.pi 3) 0
    (sine_affine_5_source_0_real E).1 (sine_affine_5_source_0_real E).2 ?_ hr
  norm_num [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, sineAffineSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

def rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm : CalculusRule :=
  rationalSineHalfAngleRule rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm (fun S =>
    let A := .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") S)) (.int 2)
    let B := .app2 .root (.app2 .mul (.var "g") S) (.int 2)
    let C := .app2 .add (.var "c") (.app2 .mul (.var "d") S)
    .app2 .mul A (.pow (.app2 .mul B C) (.int (-1))))

private theorem rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.conditions
      rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.body
      rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.result
      rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.integrals
      rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "g" = g at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := by
    intro h
    have hzero : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
    apply hx.2.2
    simp [h, hzero]
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hC, by tauto, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm_holds_real : rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAtConstantPhase, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAsPrinted.heads, rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.heads] using ellipticE_allHeadsHaveMeaning_real)
    exact ⟨E, (sineAffineSample Real.pi 3), 0, hE, sine_affine_5_source_0_real E⟩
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

end OSR.Rubi
