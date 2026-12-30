module

public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules029To031
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.Elliptic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sineSourceWitness31 (s : String) : ℝ :=
  if s = "b" then 2 else if s = "a" ∨ s = "c" ∨ s = "A" ∨ s = "B" then 1 else 0

/-- Retain only the printed scalar tests. -/
def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm with
    id := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.conditions.take 5
    excluded := []
    offCutReal := [] }

def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.heads

private theorem sine_source_witness_31 (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted (sineSourceWitness31) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, sineSourceWitness31, Real.sin_pi_div_six, Real.cos_pi_div_six, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, sineSourceWitness31, Real.sin_pi_div_six, Real.cos_pi_div_six, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- The stationary phase is a regular source; the written multiplier divides by its zero slope. -/
theorem rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted) rfl (sineSourceWitness31) 0
    (sine_source_witness_31 E).1 (sine_source_witness_31 E).2 ?_ hr
  norm_num [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, sineSourceWitness31, Real.sin_pi_div_six, Real.cos_pi_div_six, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted with
    id := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.body }

theorem rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, evalWithPowers, Function.update]

def sineResidual31 (S : Expr) : Expr :=
  (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") S)) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") S)) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") S)) (.int 2))) (.int (-1))))

def sineSourcePhase31 : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted sineResidual31 with
    id := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.id ++ "SineHalfAngle"
    excluded := [.app1 .sin sineSourcePhase31] }

def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.heads : List HeadSemantics := []

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted (fun _ S => sineResidual31 S) with
    id := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.id ++ "CosineHalfAngle"
    excluded := [.app1 .cos sineSourcePhase31] }

def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.heads : List HeadSemantics := []

private theorem sine_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.conditions rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule] at hf
  slope_values [rationalSineHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_sin_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sineSourcePhase31, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem sine_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.excluded)
      rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.result rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.integrals rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, undefinedAtZerosOf, sineResidual31, sineSourcePhase31] at hc ht ⊢
  simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm] at hc ht ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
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
  refine ⟨hB, ⟨hQ, hQ, ⟨⟨hQ, hx.1.1⟩, hQ, hx.1.2⟩, hx.2⟩, hf, trivial, ?_, hDy0⟩
  rw [hDy]
  generalize 1 + ((FieldInterpretation.real.withHeadInterpretation E).sin (2⁻¹ * (e+f*x)) * ((FieldInterpretation.real.withHeadInterpretation E).cos (2⁻¹ * (e+f*x)))⁻¹)^2 = q at hQ ⊢
  field_simp; ring

theorem rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle_holds_real : rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle.heads], fun E _ =>
    ⟨sine_chart_isolated E, sine_chart E⟩⟩

private theorem cosine_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.conditions rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sineSourcePhase31, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem cosine_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.excluded)
      rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.result rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.integrals rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, undefinedAtZerosOf, sineResidual31, sineSourcePhase31] at hc ht ⊢
  simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm] at hc ht ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  obtain ⟨hx, hz⟩ := hx
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  obtain ⟨hB, hQ, _, hSeq, hDy, hDy0⟩ := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hcos ▸ hz) hf
  dsimp [u, I] at hSeq hDy hDy0 hQ hB hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, hQ, ⟨⟨hQ, hx.1.1⟩, hQ, hx.1.2⟩, hx.2⟩, hf, trivial, ?_, hDy0⟩
  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp; ring

theorem rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle_holds_real : rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle.heads], fun E _ =>
    ⟨cosine_chart_isolated E, cosine_chart E⟩⟩

/-- A stationary primitive and two complementary rational coordinates cover the printed source. -/
theorem rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticE_allHeadsHaveMeaning_real
    exact ⟨E, sineSourceWitness31, 0, hE, sine_source_witness_31 E⟩
  · intro E _ env t ⟨_, ht⟩
    by_cases hf : env "f" = 0
    · refine ⟨rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase, by simp, ?_, ht⟩
      simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAtConstantPhase, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
    · by_cases hs : Real.sin (env "e" + env "f" * t) = 0
      · have hc : Real.cos (env "e" + env "f" * t) ≠ 0 := by
          intro hc
          simpa [hs, hc] using Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
        have H : Continuous (fun x : ℝ => Real.cos (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hc] with x hx h
          simpa [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sineSourcePhase31, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h
      · have H : Continuous (fun x : ℝ => Real.sin (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hs] with x hx h
          simpa [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sineSourcePhase31, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h


end OSR.Rubi
