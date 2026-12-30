module

public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsSinePiSourceWithComplementaryCharts
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
public import OSR.Toolkit.RationalHalfAngle
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! Two sine radicals without a path restriction in an auxiliary elliptic integral. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sineRadicalSample {𝕜 : Type} [Field 𝕜] (pi : 𝕜) (s : String) : 𝕜 :=
  if s = "a" ∨ s = "f" then 0 else if s = "e" then pi / 2 else 1

/-- Retain the printed tests without the added nonvanishing restrictions. -/
def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm with
    id := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.conditions.take 3
    offCutComplex := [] }

def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted with
    id := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.body }

private theorem sine_radical_83_source_0_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted (sineRadicalSample ((Real.pi : ℂ))) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, sineRadicalSample, Complex.sin_pi_div_two, complex_sqrt_one, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, sineRadicalSample, Complex.sin_pi_div_two, complex_sqrt_one, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=0, b=d=1, e=π/2, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted_not_holds_complex :
    ¬ rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted) rfl (sineRadicalSample ((Real.pi : ℂ))) 0
    (sine_radical_83_source_0_complex E).1 (sine_radical_83_source_0_complex E).2 ?_ hr
  norm_num [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, sineRadicalSample, Complex.sin_pi_div_two, complex_sqrt_one, Complex.mem_slitPlane_iff, ArgumentsHaveValuesOffCuts, CoverageReading.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm : CalculusRule :=
  rationalSineHalfAngleRule rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm (fun S =>
    let A := .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") S)) (.int 2)
    let B := .app2 .root (.app2 .mul (.var "d") S) (.int 2)
    .app2 .mul (.int 1) (.pow (.app2 .mul A B) (.int (-1))))

private theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm.conditions
      rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm.body
      rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm.result
      rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm.integrals
      rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := by
    intro h
    have hzero : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
    apply hx.2
    simp [h, hzero]
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hC, by tauto, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm_holds_complex : rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase_holds_complex : rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase.HoldsForAllExponents .complex := by
  change rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, evalWithPowers] at hf
    simp [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted_covered_by_variants_complex :
    rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads] using ellipticF_allHeadsHaveMeaning_complex)
    exact ⟨E, (sineRadicalSample (Real.pi : ℂ)), 0, hE, sine_radical_83_source_0_complex E⟩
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
def rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm with
    id := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.conditions.take 2
    offCutComplex := [] }

def rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted with
    id := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.body }

private theorem sine_radical_86_source_0_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted (sineRadicalSample (Real.pi)) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, sineRadicalSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, sineRadicalSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `a=0, b=d=1, e=π/2, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted) rfl (sineRadicalSample (Real.pi)) 0
    (sine_radical_86_source_0_real E).1 (sine_radical_86_source_0_real E).2 ?_ hr
  norm_num [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, sineRadicalSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

def rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm : CalculusRule :=
  rationalSineHalfAngleRule rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm (fun S =>
    let A := .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") S)) (.int 2)
    let B := .app2 .root (.app2 .mul (.var "d") S) (.int 2)
    .app2 .mul (.int 1) (.pow (.app2 .mul A B) (.int (-1))))

theorem rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm_holds_real : rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase_holds_real : rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAtConstantPhase, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAsPrinted.heads, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads] using ellipticF_allHeadsHaveMeaning_real)
    exact ⟨E, (sineRadicalSample Real.pi), 0, hE, sine_radical_86_source_0_real E⟩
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

private def sineQuotientSample (k : String) : ℝ :=
  if k = "b" ∨ k = "c" then 1 else if k = "e" then Real.pi / 2 else 0

/-- Retain the printed tests without the added nonvanishing restrictions. -/
def rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm with
    id := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.conditions.take 2
    offCutComplex := [] }

def rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.heads

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted with
    id := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.body }

private theorem sine_radical_77_source_0_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted sineQuotientSample 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, sineQuotientSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, sineQuotientSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- `c=b=1, d=0, e=π/2, f=0` gives a regular source and a zero displayed divisor. -/
theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted) rfl sineQuotientSample 0
    (sine_radical_77_source_0_real E).1 (sine_radical_77_source_0_real E).2 ?_ hr
  norm_num [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, sineQuotientSample, Real.sin_pi_div_two, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- Rational sine chart, used wherever the source sine is nonzero. -/
def rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted (fun S =>
    .app2 .mul (.app2 .root (.app2 .mul (.var "b") S) (.int 2))
      (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") S)) (.int 2)) (.int (-1)))) with
    id := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.id ++ "HalfAngleForm"
    excluded := [.app1 .sin sinePiPhase] }

def rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.heads : List HeadSemantics := []

private theorem sin_quotient_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.conditions rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.body rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm, rationalSineHalfAngleRule] at hf
  slope_values [rationalSineHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_sin_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem sin_quotient_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.conditions (undefinedAtZerosOf rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.body rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.excluded)
      rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.result rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.integrals rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm, rationalSineHalfAngleRule, undefinedAtZerosOf, sinePiPhase] at hc ht ⊢
  simp only [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm] at hc ht ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  obtain ⟨hx, hz⟩ := hx
  obtain ⟨hB, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hz) hf
  dsimp [u, I] at hSeq hDy hDy0 hQ hB hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hB, by tauto, hf, trivial, ?_, hDy0⟩
  rw [hDy]
  generalize 1 + ((FieldInterpretation.real.withHeadInterpretation E).sin (2⁻¹ * (e+f*x)) * ((FieldInterpretation.real.withHeadInterpretation E).cos (2⁻¹ * (e+f*x)))⁻¹)^2 = q at hQ ⊢
  field_simp; ring

theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm_holds_real : rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm.heads], fun E _ =>
    ⟨sin_quotient_chart_isolated E, sin_quotient_chart E⟩⟩

theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update]

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.heads] using ellipticPi_allHeadsHaveMeaning_real)
    exact ⟨E, sineQuotientSample, 0, hE, sine_radical_77_source_0_real E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.real, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]
    · intro env t h hf
      have hb : env "b" ≠ 0 := by
        have H := h.1 (rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted.conditions[1]!) (by simp [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm])
        intro hz
        simp [CoverageReading.real, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          hz, PowerExtension.realWithHeads, intValue?_eq_some_iff] at H
      have hn : ∀ᶠ x in 𝓝 t, 0 ≤ env "b" * Real.sin (env "e" + env "f" * x) := by
        filter_upwards [h.2] with x hx
        simpa [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          DefinedWithPowers, evalWithPowers, Function.update, intValue?_eq_some_iff] using hx.1.2
      have hsne : Real.sin (env "e" + env "f" * t) ≠ 0 := by
        intro hs
        have hc : Real.cos (env "e" + env "f" * t) ≠ 0 := by
          intro hc
          simpa [hs,hc] using Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
        have H : Continuous (fun x : ℝ => Real.cos (env "e" + env "f" * x)) := by fun_prop
        have hk : ∀ᶠ x in 𝓝 t, HasDerivAt (fun x => Real.sin (env "e" + env "f" * x))
            (Real.cos (env "e" + env "f" * x) * env "f") x ∧ Real.cos (env "e" + env "f" * x) * env "f" ≠ 0 :=
          (H.continuousAt.eventually_ne hc).mono fun x hx => ⟨hasDerivAt_const_add_mul_id.sin, mul_ne_zero hx hf⟩
        have hpos := eventually_linear_pos_of_eventually_nonneg hb hk (show ∀ᶠ x in 𝓝 t, 0 ≤ 0 + env "b" * Real.sin (env "e" + env "f" * x) by simpa using hn)
        simpa [hs] using hpos.self_of_nhds
      have H : Continuous (fun x : ℝ => Real.sin (env "e" + env "f" * x)) := by fun_prop
      refine ⟨?_, ?_⟩
      · exact fun c hc => by
          obtain rfl := List.mem_singleton.1 hc
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
      · filter_upwards [h.2, H.continuousAt.eventually_ne hsne] with x hx hs
        simpa [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormHalfAngleForm, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, rationalSineHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
          undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx hs

end OSR.Rubi
