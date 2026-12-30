module

public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsSinePiSourceWithComplementaryCharts
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
public import OSR.Toolkit.RationalHalfAngle
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.Elliptic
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

private def radialSample (k : String) : ℝ :=
  if k = "a" ∨ k = "c" then 1 else if k = "d" then 2 else 0

def sineRadicalPairResidual (product : Bool) (S : Expr) : Expr :=
  let A := Expr.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") S)) (.int 2)
  let B := Expr.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") S)) (.int 2)
  if product then .app2 .mul (.int 1) (.pow (.app2 .mul A B) (.int (-1)))
  else .app2 .mul A (.pow B (.int (-1)))

/-- Preserve both discriminants, the cross determinant, and the positive endpoint ratio test. -/
def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm with
    id := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.conditions.take 4
    offCutComplex := [] }

def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.heads

/-- At `a=c=1`, `d=2`, `b=e=f=0`, the source is constant but the printed coefficient divides by `f`. -/
theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro H
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted) rfl radialSample 0 ?_ ?_ ?_ (H.2 E hE)
  · intro c hc
    simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> real_defined [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · exact .of_forall fun x => by real_defined [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · real_defined [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]

/-- When `f=0`, multiply the constant source by `x`. -/
def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted with
    id := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.body }

theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update]

/-- Preserve both discriminants, the cross determinant, and the positive endpoint ratio test. -/
def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm with
    id := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm.conditions.take 4
    offCutComplex := [] }

def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm.heads

/-- At `a=c=1`, `d=2`, `b=e=f=0`, the source is constant but the printed coefficient divides by `f`. -/
theorem rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted_not_holds_real : ¬ rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro H
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ H.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted) rfl radialSample 0 ?_ ?_ ?_ (H.2 E hE)
  · intro c hc
    simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> real_defined [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · exact .of_forall fun x => by real_defined [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · real_defined [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]

/-- When `f=0`, multiply the constant source by `x`. -/
def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted with
    id := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm.body }

theorem rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, evalWithPowers, Function.update]

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted (sineRadicalPairResidual false) with
    id := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.id ++ "SineHalfAngle"
    excluded := [.app1 .sin sinePiPhase] }

def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.heads : List HeadSemantics := []

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted (fun _ S => (sineRadicalPairResidual false) S) with
    id := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.id ++ "CosineHalfAngle"
    excluded := [.app1 .cos sinePiPhase] }

def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.heads : List HeadSemantics := []

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted (sineRadicalPairResidual true) with
    id := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm.id ++ "SineHalfAngle"
    excluded := [.app1 .sin sinePiPhase] }

def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.heads : List HeadSemantics := []

/-- Rationalize the moving sine without distributing its radical or its divisor. -/
def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted (fun _ S => (sineRadicalPairResidual true) S) with
    id := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm.id ++ "CosineHalfAngle"
    excluded := [.app1 .cos sinePiPhase] }

def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.heads : List HeadSemantics := []

private theorem sin_ratio_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.conditions rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule] at hf
  slope_values [rationalSineHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_sin_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem sin_ratio_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.excluded)
      rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.result rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.integrals rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, undefinedAtZerosOf, sineRadicalPairResidual, sinePiPhase] at hc ht ⊢
  simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm] at hc ht ⊢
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

theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle_holds_real : rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle.heads], fun E _ =>
    ⟨sin_ratio_chart_isolated E, sin_ratio_chart E⟩⟩

private theorem cos_ratio_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.conditions rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem cos_ratio_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.excluded)
      rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.result rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.integrals rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, undefinedAtZerosOf, sineRadicalPairResidual, sinePiPhase] at hc ht ⊢
  simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm] at hc ht ⊢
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

theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle_holds_real : rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle.heads], fun E _ =>
    ⟨cos_ratio_chart_isolated E, cos_ratio_chart E⟩⟩

private theorem sin_product_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.conditions rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule] at hf
  slope_values [rationalSineHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_sin_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem sin_product_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.body rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.excluded)
      rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.result rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.integrals rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, undefinedAtZerosOf, sineRadicalPairResidual, sinePiPhase] at hc ht ⊢
  simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm] at hc ht ⊢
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

theorem rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle_holds_real : rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle.heads], fun E _ =>
    ⟨sin_product_chart_isolated E, sin_product_chart E⟩⟩

private theorem cos_product_chart_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.conditions rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.excluded := by
  intro env hc t _ e he
  let L := InterpretationLaws.realWithHeads E
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update] using hv

private theorem cos_product_chart (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.conditions (undefinedAtZerosOf rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.body rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.excluded)
      rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.result rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.integrals rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, undefinedAtZerosOf, sineRadicalPairResidual, sinePiPhase] at hc ht ⊢
  simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted] at ht ⊢
  slope_values [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm] at hc ht ⊢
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

theorem rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle_holds_real : rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle.heads], fun E _ =>
    ⟨cos_product_chart_isolated E, cos_product_chart E⟩⟩

/-- A stationary primitive and two complementary rational coordinates cover the printed source. -/
theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticPi_allHeadsHaveMeaning_real
    refine ⟨E, radialSample, 0, hE, ?_, .of_forall fun x => ?_⟩
    · intro c hc
      simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> real_defined [CoverageReading.real, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
    · real_defined [CoverageReading.real, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · intro E _ env t ⟨_, ht⟩
    by_cases hf : env "f" = 0
    · refine ⟨rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, by simp, ?_, ht⟩
      simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAtConstantPhase, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
    · by_cases hs : Real.sin (env "e" + env "f" * t) = 0
      · have hc : Real.cos (env "e" + env "f" * t) ≠ 0 := by
          intro hc
          simpa [hs, hc] using Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
        have H : Continuous (fun x : ℝ => Real.cos (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hc] with x hx h
          simpa [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h
      · have H : Continuous (fun x : ℝ => Real.sin (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hs] with x hx h
          simpa [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h

/-- A stationary primitive and two complementary rational coordinates cover the printed source. -/
theorem rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticF_allHeadsHaveMeaning_real
    refine ⟨E, radialSample, 0, hE, ?_, .of_forall fun x => ?_⟩
    · intro c hc
      simp only [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> real_defined [CoverageReading.real, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
    · real_defined [CoverageReading.real, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, radialSample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, intValue_real_two]
  · intro E _ env t ⟨_, ht⟩
    by_cases hf : env "f" = 0
    · refine ⟨rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase, by simp, ?_, ht⟩
      simp [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAtConstantPhase, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
    · by_cases hs : Real.sin (env "e" + env "f" * t) = 0
      · have hc : Real.cos (env "e" + env "f" * t) ≠ 0 := by
          intro hc
          simpa [hs, hc] using Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
        have H : Continuous (fun x : ℝ => Real.cos (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hc] with x hx h
          simpa [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormCosineHalfAngle, rationalHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h
      · have H : Continuous (fun x : ℝ => Real.sin (env "e" + env "f" * x)) := by fun_prop
        refine ⟨rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle, by simp, ?_, ?_⟩
        · simp [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hf]
        · filter_upwards [ht, H.continuousAt.eventually_ne hs] with x hx h
          simpa [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormAsPrinted, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedForm, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormSineHalfAngle, rationalSineHalfAngleRule, CoverageReading.real, undefinedAtZerosOf,
            undefinedOnBranchCutsOf, sinePiPhase, DefinedWithPowers, evalWithPowers, Function.update,
            FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using And.intro hx h

end OSR.Rubi
