module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules015To019
public import OSR.Toolkit.RationalHalfAngle
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantPrimitive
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

end OSR.Rubi
