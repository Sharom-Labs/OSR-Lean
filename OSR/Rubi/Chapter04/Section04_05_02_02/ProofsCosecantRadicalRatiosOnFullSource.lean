module

public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules024To033
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! Cosecant radical ratios without a path restriction in an auxiliary elliptic integral. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def cscRatioSample {𝕜 : Type} [Field 𝕜] (pi : 𝕜) (s : String) : 𝕜 :=
  if s = "a" then 2 else if s = "c" then 3 else if s = "e" then pi / 2 else if s = "f" then 0 else 1

/-- Keep just the three printed discriminant tests. -/
def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted : CalculusRule :=
  { rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm with
    id := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:33"
    conditions := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.conditions.take 3
    offCutComplex := [] }

def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads : List HeadSemantics := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.heads

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted with
    id := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.id ++ "AtConstantPhase"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:33"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.body }

private theorem csc_ratio_source_1_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted (cscRatioSample (Real.pi)) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=2, b=d=1, c=3, e=π/2, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted) rfl (cscRatioSample (Real.pi)) 0
    (csc_ratio_source_1_real E).1 (csc_ratio_source_1_real E).2 ?_ hr
  norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioSample, Real.sin_pi_div_two, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

private theorem csc_ratio_source_1_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted (cscRatioSample ((Real.pi : ℂ))) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioSample, Complex.sin_pi_div_two, complex_sqrt_four, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, ComplexFunctions.csc, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioSample, Complex.sin_pi_div_two, complex_sqrt_four, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, ComplexFunctions.csc, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=2, b=d=1, c=3, e=π/2, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted_not_holds_complex :
    ¬ rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted) rfl (cscRatioSample ((Real.pi : ℂ))) 0
    (csc_ratio_source_1_complex E).1 (csc_ratio_source_1_complex E).2 ?_ hr
  norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioSample, Complex.sin_pi_div_two, complex_sqrt_four, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, ComplexFunctions.csc, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

def cscRadicalRatio (a b c d : String) (S : Expr) : Expr :=
  let A := .app2 .root (.app2 .add (.var a) (.app2 .mul (.var b) S)) (.int 2)
  let B := .app2 .root (.app2 .add (.var c) (.app2 .mul (.var d) S)) (.int 2)
  .app2 .mul (.app2 .mul S A) (.pow B (.int (-1)))

def cscRadicalRatioHalfAngle (r : CalculusRule) (a b c d : String) : CalculusRule :=
  rationalSineHalfAngleRule r (fun s => cscRadicalRatio a b c d (.pow s (.int (-1))))

private theorem csc_radical_ratio_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (r : CalculusRule) (a b c d : String)
    (ha : a ≠ "x") (hb' : b ≠ "x") (hc' : c ≠ "x") (hd : d ≠ "x")
    (hb : r.body = cscRadicalRatio a b c d (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) :
    SubstitutionHoldsForAllExponents I P "x"
      (cscRadicalRatioHalfAngle r a b c d).conditions
      (cscRadicalRatioHalfAngle r a b c d).body
      (cscRadicalRatioHalfAngle r a b c d).result
      (cscRadicalRatioHalfAngle r a b c d).integrals
      (cscRadicalRatioHalfAngle r a b c d).substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [cscRadicalRatioHalfAngle, rationalSineHalfAngleRule, hb] at hc ht ⊢
  slope_values [cscRadicalRatio] at hc ht ⊢
  simp only [Function.update_of_ne ha, Function.update_of_ne hb', Function.update_of_ne hc', Function.update_of_ne hd] at ht ⊢
  generalize env a = A, env b = B, env "e" = e, env "f" = f, env c = C, env d = D at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := L.fn.csc_ne _ hx.1.1
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, ← L.fn.csc_eq, one_mul]
  refine ⟨hC, by tauto, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm (fun s =>
    let S := .pow s (.int (-1))
    let A := .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") S)) (.int 2)
    let B := .app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") S)) (.int 2)
    .app2 .mul (.app2 .mul S A) (.pow B (.int (-1)))) with
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:33" }

theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_real : rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  csc_radical_ratio_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm "a" "b" "c" "d" (by decide) (by decide) (by decide) (by decide) rfl

theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_complex : rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| csc_radical_ratio_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm "a" "b" "c" "d" (by decide) (by decide) (by decide) (by decide) rfl


theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase_holds_real : rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted_covered_by_variants_real :
    rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.CoveredByVariants rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads
      (by simpa [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.heads] using ellipticPi_allHeadsHaveMeaning_real)
    exact ⟨E, (cscRatioSample Real.pi), 0, hE, csc_ratio_source_1_real E⟩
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

theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase_holds_complex : rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.HoldsForAllExponents .complex := by
  change rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, evalWithPowers] at hf
    simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted_covered_by_variants_complex :
    rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.CoveredByVariants rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads
      (by simpa [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.heads, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.heads] using ellipticPi_allHeadsHaveMeaning_complex)
    exact ⟨E, (cscRatioSample (Real.pi : ℂ)), 0, hE, csc_ratio_source_1_complex E⟩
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

/-- Retain the two printed algebraic tests without the added divisor guards. -/
def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted : CalculusRule :=
  { rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm with
    id := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.id ++ "AsPrinted"
    conditions := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.conditions.take 2 }

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted with
    id := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.body }

def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm : CalculusRule :=
  cscRadicalRatioHalfAngle rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm "c" "d" "a" "b"

theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm_holds_real : rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  csc_radical_ratio_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm "c" "d" "a" "b" (by decide) (by decide) (by decide) (by decide) rfl

theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase_holds_real : rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, evalWithPowers, Function.update]

private def cscRatioLogSample (s : String) : ℝ :=
  if s = "a" then -1 else if s = "e" then Real.pi / 6 else if s = "f" then 0 else 1

private theorem csc_ratio_log_source_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted cscRatioLogSample 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [Toolkit.productExpression, Toolkit.sumExpression, Toolkit.integerExpression, Toolkit.variableExpression, Toolkit.powerExpression, Toolkit.rootExpression, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioLogSample, Real.sin_pi_div_six, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [Toolkit.productExpression, Toolkit.sumExpression, Toolkit.integerExpression, Toolkit.variableExpression, Toolkit.powerExpression, Toolkit.rootExpression, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioLogSample, Real.sin_pi_div_six, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=-1, b=c=d=1, e=π/6, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.HoldsForAllExponents .real := by
  intro h
  let E : HeadInterpretation ℝ := FieldInterpretation.real.ext
  have hr := h
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted) rfl cscRatioLogSample 0
    (csc_ratio_log_source_real E).1 (csc_ratio_log_source_real E).2 ?_ hr
  norm_num [Toolkit.productExpression, Toolkit.sumExpression, Toolkit.integerExpression, Toolkit.variableExpression, Toolkit.powerExpression, Toolkit.rootExpression, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cscRatioLogSample, Real.sin_pi_div_six, RealFunctions.csc, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted_covered_by_variants_real :
    rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAsPrinted.CoveredByVariants [] [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAtConstantPhase, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real []
      (by simp [AllHeadsHaveMeaning])
    exact ⟨E, cscRatioLogSample, 0, hE, csc_ratio_log_source_real E⟩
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
