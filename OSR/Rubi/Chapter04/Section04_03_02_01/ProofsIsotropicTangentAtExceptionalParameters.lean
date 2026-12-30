module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Toolkit.StationaryTangent
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.TangentCoordinate
import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsSubstitution
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.UndefinedSubstitutionResult
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! At zero slope, the displayed isotropic tangent substitutions divide by zero. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def stationaryIsotropicSample (m : ℂ) (s : String) : ℂ :=
  if s = "a" ∨ s = "c" then 1 else if s = "b" then Complex.I else
  if s = "m" then m else if s = "n" then -2 else 0

def rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAsPrinted : CalculusRule :=
  { rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution with id := rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution.id ++ "AsPrinted" }

/-- The printed selectors admit `f = 0`, where the result divides by zero on a regular source neighborhood. -/
theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAsPrinted_not_holds_complex : ¬ rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAsPrinted) rfl (by decide)
    (stationaryIsotropicSample 0) 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAsPrinted, rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
    complex_defined [Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, stationaryIsotropicSample, Complex.I_sq, Complex.I_ne_zero]
  · refine .of_forall fun x => ?_
    complex_defined [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAsPrinted, rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, stationaryIsotropicSample,
      Complex.tan, ComplexFunctions.sec, complex_sqrt_one, Complex.one_mem_slitPlane,
      Complex.mem_slitPlane_iff]
  · intro Φ
    complex_defined [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAsPrinted, rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, stationaryIsotropicSample, Complex.tan, ComplexFunctions.sec,
      complex_sqrt_one, Complex.mem_slitPlane_iff, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers]

def rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution

theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtZeroSlope_holds_complex : rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtZeroSlope, atZeroTangentSlope, rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, evalWithPowers, Function.update, hf]
  · intro env t
    rfl

def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAsPrinted : CalculusRule :=
  { rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction with id := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.id ++ "AsPrinted" }

/-- The printed selectors admit `f = 0`, where the result divides by zero on a regular source neighborhood. -/
theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAsPrinted_not_holds_complex : ¬ rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAsPrinted) rfl (by decide)
    (stationaryIsotropicSample 2) 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAsPrinted, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    complex_defined [stationaryIsotropicSample, Complex.I_sq, Complex.I_ne_zero]
  · refine .of_forall fun x => ?_
    complex_defined [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAsPrinted, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, stationaryIsotropicSample,
      Complex.tan, ComplexFunctions.sec, complex_sqrt_one, Complex.one_mem_slitPlane,
      Complex.mem_slitPlane_iff]
  · intro Φ
    complex_defined [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAsPrinted, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, stationaryIsotropicSample, Complex.tan, ComplexFunctions.sec,
      complex_sqrt_one, Complex.mem_slitPlane_iff, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers]

def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAtZeroSlope_holds_complex : rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionAtZeroSlope, atZeroTangentSlope, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, evalWithPowers, Function.update, hf]
  · intro env t
    rfl

def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAsPrinted : CalculusRule :=
  { rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction with id := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.id ++ "AsPrinted" }

/-- The printed selectors admit `f = 0`, where the result divides by zero on a regular source neighborhood. -/
theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAsPrinted_not_holds_complex : ¬ rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAsPrinted) rfl (by decide)
    (stationaryIsotropicSample 1) 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAsPrinted, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    complex_defined [stationaryIsotropicSample, Complex.I_sq, Complex.I_ne_zero]
  · refine .of_forall fun x => ?_
    complex_defined [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAsPrinted, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, stationaryIsotropicSample,
      Complex.tan, ComplexFunctions.sec, complex_sqrt_one, Complex.one_mem_slitPlane,
      Complex.mem_slitPlane_iff]
  · intro Φ
    complex_defined [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAsPrinted, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, stationaryIsotropicSample, Complex.tan, ComplexFunctions.sec,
      complex_sqrt_one, Complex.mem_slitPlane_iff, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers]

def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAtZeroSlope_holds_complex : rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionAtZeroSlope, atZeroTangentSlope, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, evalWithPowers, Function.update, hf]
  · intro env t
    rfl


/-- The nonzero coefficients follow from the source domain and the printed tests. -/
def rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtNonzeroSlope : CalculusRule :=
  { rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution with
    id := rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution.id ++ "AtNonzeroSlope"
    conditions := rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution.conditions ++ [.ne (.var "f") (.int 0)] }

theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtNonzeroSlope_holds_complex : rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionAtNonzeroSlope.HoldsForAllExponents .complex := by
  intro env hc t hF
  have hiso : env "a" ^ 2 + env "b" ^ 2 = 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_natCast,
      Toolkit.sumExpression, powerExpression, variableExpression, integerExpression] using
      (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
  have ha : env "a" ≠ 0 := by
    intro ha
    have hb : env "b" = 0 := by simpa [ha] using hiso
    have hdet := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
    simp [Toolkit.sumExpression, Toolkit.productExpression, variableExpression, integerExpression,
      evalWithPowers, ha, hb] at hdet
  have hb : env "b" ≠ 0 := by
    intro hb
    exact ha (by simpa [hb] using hiso)
  have H := rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate_holds_complex
  refine H env (fun c hm => ?_) t hF
  simp only [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc _ (List.mem_of_getElem? (i := 0) rfl)
  · exact hc _ (List.mem_of_getElem? (i := 1) rfl)
  · exact hc _ (List.mem_of_getElem? (i := 2) rfl)
  · exact ⟨trivial, trivial, by simpa [evalWithPowers] using ha⟩
  · exact ⟨trivial, trivial, by simpa [evalWithPowers] using hb⟩
  · exact hc _ (List.mem_of_getElem? (i := 3) rfl)


/-- Keep both tangent power bases intact after changing coordinate. -/
def twoAffineTangentChartIntegrand : Expr :=
  .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))
    (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))

def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate : CalculusRule :=
  tangentChart rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction twoAffineTangentChartIntegrand

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate.conditions rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate.body
      rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate.result rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate.integrals rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_true_left]
  simp only [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate, tangentChart, tangentCoordinate, twoAffineTangentChartIntegrand] at hc ht ⊢
  slope_values [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction] at hc ht ⊢
  have hf : env "f" ≠ 0 := hc
  refine ⟨(env "f")⁻¹, .of_forall fun x hx => ?_⟩
  let u := env "e" + env "f" * x
  have htan : I.tanDefined u := hx.1.1
  have hj := tangent_jacobian L u htan
  have hq : 1 + I.tan u ^ 2 ≠ 0 := hj ▸ inv_ne_zero (pow_ne_zero 2 (L.fn.tan_ne _ htan))
  refine ⟨?_, ⟨hq, ?_⟩, hf, rfl, ?_, ?_⟩
  · exact ⟨htan, FunctionHasDerivativeAt.tan L.fn htan rfl⟩
  · exact ⟨hx.1.2, hx.2.2⟩
  · change (env "f")⁻¹ * ((1 + I.tan u^2)⁻¹ * _ * ((1 + I.tan u^2) * env "f")) = _
    field_simp
  · exact mul_ne_zero hq hf

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate_holds_complex : rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionTangentCoordinate : CalculusRule :=
  tangentChart rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction twoAffineTangentChartIntegrand

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionTangentCoordinate_holds_complex : rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionTangentCoordinate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionTangentCoordinate_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
