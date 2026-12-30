module

public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules015To019
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! Cosecant radicals without a path restriction in an auxiliary elliptic integral. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def stationaryCscSample (s : String) : ℂ :=
  if s = "a" then 2 else if s = "b" then 1 else if s = "c" then (Real.pi : ℂ)/2 else 0

def rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted : CalculusRule :=
  { rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm with
    id := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.id ++ "AsPrinted"
    conditions := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.conditions.take 1
    offCutComplex := [] }

def rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads : List HeadSemantics := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.heads

/-- With `a=2`, `b=1`, `c=π/2`, and `d=x=0`, the source has a value but the displayed result divides by zero. -/
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted_not_holds_complex :
    ¬ rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted) rfl stationaryCscSample 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · intro c hc
    simp only [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
    subst c
    complex_defined [stationaryCscSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · refine .of_forall fun v => ?_
    complex_defined [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, stationaryCscSample,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ComplexFunctions.csc,
      Complex.sin_pi_div_two, complex_sqrt_three, Complex.mem_slitPlane_iff]

  · complex_defined [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, stationaryCscSample,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ComplexFunctions.csc,
      Complex.cot, Complex.sin_pi_div_two, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts]

def rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope : CalculusRule :=
  { rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm with
    id := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.id ++ "AtZeroSlope"
    offCutComplex := []
    conditions := [.eq (.var "d") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.body }

theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope_holds_complex : rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hd : env "d" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, evalWithPowers, Function.update, hd]
  · intro env t
    rfl

def rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm : CalculusRule :=
  rationalSineHalfAngleRule rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm (fun s =>
    let B := .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow s (.int (-1))))) (.int 2)
    B) "c" "d"

private theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm.conditions
      rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm.body
      rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm.result
      rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm.integrals
      rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = e, env "d" = f at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := L.fn.csc_ne _ hx.1
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, ← L.fn.csc_eq, one_mul]
  refine ⟨hC, ⟨hQ, ⟨hQ, hs⟩, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm_holds_real : rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm_holds_complex : rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex


def rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted : CalculusRule :=
  { rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm with
    id := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.id ++ "AsPrinted"
    conditions := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.conditions.take 1
    offCutComplex := [] }

def rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads : List HeadSemantics := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.heads

/-- With `a=2`, `b=1`, `c=π/2`, and `d=x=0`, the source has a value but the displayed result divides by zero. -/
theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted_not_holds_complex :
    ¬ rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted) rfl stationaryCscSample 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · intro c hc
    simp only [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
    subst c
    complex_defined [stationaryCscSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · refine .of_forall fun v => ?_
    complex_defined [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, stationaryCscSample,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ComplexFunctions.csc,
      Complex.sin_pi_div_two, complex_sqrt_three, Complex.mem_slitPlane_iff]
  · complex_defined [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, stationaryCscSample,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ComplexFunctions.csc,
      Complex.cot, Complex.sin_pi_div_two, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts]

def rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope : CalculusRule :=
  { rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm with
    id := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.id ++ "AtZeroSlope"
    offCutComplex := []
    conditions := [.eq (.var "d") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.body }

theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope_holds_complex : rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hd : env "d" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update, hd]
  · intro env t
    rfl

def rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm : CalculusRule :=
  rationalSineHalfAngleRule rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm (fun s =>
    let B := .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow s (.int (-1))))) (.int 2)
    .app2 .mul (.int 1) (.pow B (.int (-1)))) "c" "d"

private theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm.conditions
      rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm.body
      rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm.result
      rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm.integrals
      rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = e, env "d" = f at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := L.fn.csc_ne _ hx.1.1
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, ← L.fn.csc_eq, one_mul]
  refine ⟨hC, ⟨hQ, ⟨⟨hQ, hs⟩, hx.1.2⟩, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_real : rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_complex : rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

private def singleCscSample {𝕜 : Type} [Field 𝕜] (pi : 𝕜) (s : String) : 𝕜 :=
  if s = "a" then 2 else if s = "c" then pi / 2 else if s = "d" then 0 else 1

private theorem single_csc_source_0_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted (singleCscSample (Real.pi)) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, singleCscSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, singleCscSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=2, b=1, c=π/2, d=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted) rfl (singleCscSample (Real.pi)) 0
    (single_csc_source_0_real E).1 (single_csc_source_0_real E).2 ?_ hr
  norm_num [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, singleCscSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

private theorem single_csc_source_0_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted (singleCscSample ((Real.pi : ℂ))) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, singleCscSample, Complex.sin_pi_div_two, complex_sqrt_three, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, ComplexFunctions.csc, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, singleCscSample, Complex.sin_pi_div_two, complex_sqrt_three, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, ComplexFunctions.csc, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope_holds_real : rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope.HoldsForAllExponents .real := by
  change rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted_covered_by_variants_real :
    rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.CoveredByVariants rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads
      (by simpa [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.heads] using ellipticPi_allHeadsHaveMeaning_real)
    exact ⟨E, (singleCscSample Real.pi), 0, hE, single_csc_source_0_real E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "d")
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
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted_covered_by_variants_complex :
    rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.CoveredByVariants rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormHalfAngleForm] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads
      (by simpa [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormAsPrinted.heads, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.heads] using ellipticPi_allHeadsHaveMeaning_complex)
    exact ⟨E, (singleCscSample (Real.pi : ℂ)), 0, hE, single_csc_source_0_complex E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "d")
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

private theorem single_csc_source_1_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted (singleCscSample (Real.pi)) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, singleCscSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, singleCscSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=2, b=1, c=π/2, d=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted) rfl (singleCscSample (Real.pi)) 0
    (single_csc_source_1_real E).1 (single_csc_source_1_real E).2 ?_ hr
  norm_num [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, singleCscSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

private theorem single_csc_source_1_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted (singleCscSample ((Real.pi : ℂ))) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, singleCscSample, Complex.sin_pi_div_two, complex_sqrt_three, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, ComplexFunctions.csc, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, singleCscSample, Complex.sin_pi_div_two, complex_sqrt_three, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, ComplexFunctions.csc, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope_holds_real : rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope.HoldsForAllExponents .real := by
  change rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted_covered_by_variants_real :
    rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.CoveredByVariants rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads
      (by simpa [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.heads] using ellipticPi_allHeadsHaveMeaning_real)
    exact ⟨E, (singleCscSample Real.pi), 0, hE, single_csc_source_1_real E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "d")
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
theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted_covered_by_variants_complex :
    rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.CoveredByVariants rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAtZeroSlope, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormHalfAngleForm] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads
      (by simpa [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormAsPrinted.heads, rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.heads] using ellipticPi_allHeadsHaveMeaning_complex)
    exact ⟨E, (singleCscSample (Real.pi : ℂ)), 0, hE, single_csc_source_1_complex E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "d")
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
