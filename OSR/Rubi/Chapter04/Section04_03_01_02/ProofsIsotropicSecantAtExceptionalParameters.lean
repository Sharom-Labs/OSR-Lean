module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Toolkit.StationaryTangent
import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsSubstitution
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantPrimitive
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

def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAsPrinted : CalculusRule :=
  { rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution with id := rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution.id ++ "AsPrinted" }

/-- The printed selectors admit `f = 0`, where the result divides by zero on a regular source neighborhood. -/
theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAsPrinted_not_holds_complex : ¬ rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAsPrinted) rfl (by decide)
    (stationaryIsotropicSample 0) 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAsPrinted, rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    complex_defined [Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, stationaryIsotropicSample, Complex.I_sq, Complex.I_ne_zero]
  · refine .of_forall fun x => ?_
    complex_defined [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAsPrinted, rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, stationaryIsotropicSample,
      Complex.tan, ComplexFunctions.sec, complex_sqrt_one, Complex.one_mem_slitPlane,
      Complex.mem_slitPlane_iff]
  · intro Φ
    complex_defined [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAsPrinted, rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, stationaryIsotropicSample, Complex.tan, ComplexFunctions.sec,
      complex_sqrt_one, Complex.mem_slitPlane_iff, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers]

def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtZeroSlope : CalculusRule := atZeroTangentSlope rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution

theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtZeroSlope_holds_complex : rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtZeroSlope.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtZeroSlope, atZeroTangentSlope, rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, powerExpression, integerExpression, variableExpression, evalWithPowers, Function.update, hf]
  · intro env t
    rfl

/-- The nonzero coefficients follow from the source domain and the printed tests. -/
def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtNonzeroSlope : CalculusRule :=
  { rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution with
    id := rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution.id ++ "AtNonzeroSlope"
    conditions := rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution.conditions ++ [.ne (.var "f") (.int 0)] }

theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtNonzeroSlope_holds_complex : rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtNonzeroSlope.HoldsForAllExponents .complex := by
  intro env hc t hF
  have hiso : env "a" ^ 2 + env "b" ^ 2 = 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_natCast,
      Toolkit.sumExpression, powerExpression, variableExpression, integerExpression] using
      (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
  have ha : env "a" ≠ 0 := by
    intro ha
    have hb : env "b" = 0 := by simpa [ha] using hiso
    have hs := hF.self_of_nhds
    norm_num [HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PrincipalDomain.complex, PowerExtension.complex,
      Function.update, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionAtNonzeroSlope, rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, Toolkit.sumExpression, Toolkit.productExpression,
      powerExpression, rootExpression, variableExpression, integerExpression, ha, hb,
      (complex_sqrt_eq_zero 0).2 rfl, Complex.mem_slitPlane_iff] at hs
  have hb : env "b" ≠ 0 := by
    intro hb
    exact ha (by simpa [hb] using hiso)
  have H := rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate_holds_complex
  refine H env (fun c hm => ?_) t hF
  simp only [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hc _ (List.mem_of_getElem? (i := 0) rfl)
  · exact ⟨trivial, trivial, by simpa [evalWithPowers] using ha⟩
  · exact ⟨trivial, trivial, by simpa [evalWithPowers] using hb⟩
  · exact hc _ (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi
