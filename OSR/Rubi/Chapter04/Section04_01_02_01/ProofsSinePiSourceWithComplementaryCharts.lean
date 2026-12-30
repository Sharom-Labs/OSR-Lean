module

public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To081
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

private def stationarySample (k : String) : ℝ :=
  if k = "a" then 2 else if k = "b" ∨ k = "c" then 1 else 0

/-- Preserve both discriminants, the cross determinant, and the positive endpoint test. -/
def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm with
    id := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.conditions.take 4
    offCutComplex := [] }

def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.heads

/-- At `a=2`, `b=c=1`, `d=e=f=0`, the source is constant but the printed coefficient divides by `f`. -/
theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro H
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted) rfl stationarySample 0 ?_ ?_ ?_ (H.2 E hE)
  · intro c hc
    simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> real_defined [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · exact .of_forall fun x => by real_defined [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · real_defined [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]

/-- When `f=0`, multiply the constant source by `x`. -/
def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted with
    id := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.body }

theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update]

/-- Preserve both discriminants, the cross determinant, and the positive endpoint test. -/
def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm with
    id := rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.conditions.take 4
    offCutComplex := [] }

def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.heads

/-- At `a=2`, `b=c=1`, `d=e=f=0`, the source is constant but the printed coefficient divides by `f`. -/
theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro H
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted) rfl stationarySample 0 ?_ ?_ ?_ (H.2 E hE)
  · intro c hc
    simp only [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> real_defined [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · exact .of_forall fun x => by real_defined [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · real_defined [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]

/-- When `f=0`, multiply the constant source by `x`. -/
def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted with
    id := rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.body }

theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update]

def sinePiResidual (S : Expr) : Expr :=
  .app2 .mul (.int 1) (.pow (.app2 .mul
    (.app2 .add (.var "a") (.app2 .mul (.var "b") S))
    (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") S)) (.int 2))) (.int (-1)))

def sinePiPhase : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted sinePiResidual with
    id := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "SineHalfAngle"
    excluded := [.app1 .sin sinePiPhase] }

def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.heads : List HeadSemantics := []

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted (fun _ S => sinePiResidual S) with
    id := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "CosineHalfAngle"
    excluded := [.app1 .cos sinePiPhase] }

def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.heads : List HeadSemantics := []

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted sinePiResidual with
    id := rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "SineHalfAngle"
    excluded := [.app1 .sin sinePiPhase] }

def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.heads : List HeadSemantics := []

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted (fun _ S => sinePiResidual S) with
    id := rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.id ++ "CosineHalfAngle"
    excluded := [.app1 .cos sinePiPhase] }

def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.heads : List HeadSemantics := []

private theorem sin_pi_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.conditions rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule] at hf
  slope_values [rationalSineHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_sin_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem sin_pi_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.excluded)
      rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.result rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.integrals rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, undefinedAtZerosOf, sinePiResidual, sinePiPhase] at hc ht ⊢
  simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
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

theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle_holds_real : rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.heads], fun E _ =>
    ⟨sin_pi_chart_isolated E, sin_pi_chart E⟩⟩

theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle_holds_real : rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle.heads], fun E _ =>
    ⟨sin_pi_chart_isolated E, sin_pi_chart E⟩⟩

private theorem cos_pi_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.conditions rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem cos_pi_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.excluded)
      rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.result rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.integrals rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, undefinedAtZerosOf, sinePiResidual, sinePiPhase] at hc ht ⊢
  simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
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
  refine ⟨hB, by tauto, hf, trivial, ?_, hDy0⟩
  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp; ring

theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle_holds_real : rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.heads], fun E _ =>
    ⟨cos_pi_chart_isolated E, cos_pi_chart E⟩⟩

theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle_holds_real : rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle.heads], fun E _ =>
    ⟨cos_pi_chart_isolated E, cos_pi_chart E⟩⟩

/-- A stationary primitive and two complementary rational coordinates cover the printed source. -/
theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticPi_allHeadsHaveMeaning_real
    refine ⟨E, stationarySample, 0, hE, ?_, .of_forall fun x => ?_⟩
    · intro c hc
      simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> real_defined [CoverageReading.real, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
    · real_defined [CoverageReading.real, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · intro E _ env t ⟨_, ht⟩
    by_cases hf : env "f" = 0
    · refine ⟨rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, by simp, ?_, ht⟩
      simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
    · by_cases hs : Real.sin (env "e" + env "f" * t) = 0
      · have hc : Real.cos (env "e" + env "f" * t) ≠ 0 := by
          intro hc
          simpa [hs, hc] using Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
        have H : Continuous (fun x : ℝ => Real.cos (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hc] with x hx h
          simpa [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h
      · have H : Continuous (fun x : ℝ => Real.sin (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hs] with x hx h
          simpa [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h

/-- A stationary primitive and two complementary rational coordinates cover the printed source. -/
theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticPi_allHeadsHaveMeaning_real
    refine ⟨E, stationarySample, 0, hE, ?_, .of_forall fun x => ?_⟩
    · intro c hc
      simp only [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> real_defined [CoverageReading.real, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
    · real_defined [CoverageReading.real, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, stationarySample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · intro E _ env t ⟨_, ht⟩
    by_cases hf : env "f" = 0
    · refine ⟨rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, by simp, ?_, ht⟩
      simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAtConstantPhase, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
    · by_cases hs : Real.sin (env "e" + env "f" * t) = 0
      · have hc : Real.cos (env "e" + env "f" * t) ≠ 0 := by
          intro hc
          simpa [hs, hc] using Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
        have H : Continuous (fun x : ℝ => Real.cos (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hc] with x hx h
          simpa [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h
      · have H : Continuous (fun x : ℝ => Real.sin (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hs] with x hx h
          simpa [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h

end OSR.Rubi
