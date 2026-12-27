module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules001To025
public import OSR.Toolkit.NestedTrigMagnitudeReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Factor the constant magnitude of a nested tan power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Extract the magnitude of the outer scale without changing the nested power's phase. -/
def rubi04_03_07Rule003ExtractNestedPowerMagnitude : CalculusRule :=
  { rubi04_03_07Rule003FunctionTimesTanPowerRewriting with
    id := "integration.rubi04_03_07Rule003ExtractNestedPowerMagnitude"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:2"
    result := mul (.pow (magnitude (v "b")) (v "p")) (v "I1")
    integrals := [("I1", mul (.fn "u" (.args [v "x"])) (normalized (v "b") (nestedTrigMagnitudeBase .tan) (v "p")))]
    conditions := [] }

def rubi04_03_07Rule003ExtractNestedPowerMagnitude.heads : List HeadSemantics := []

theorem rubi04_03_07Rule003ExtractNestedPowerMagnitude_holds_real :
    rubi04_03_07Rule003ExtractNestedPowerMagnitude.HoldsForAllExponentsWithHeads rubi04_03_07Rule003ExtractNestedPowerMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule003ExtractNestedPowerMagnitude.heads], fun E _ => ?_⟩
  exact weighted_nested_trig_magnitude_holds (InterpretationLaws.realWithHeads E)
    (MagnitudePowerTransfer.real_with_heads E) (.fn "u" (.args [v "x"])) (nestedTrigMagnitudeBase .tan)

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then Real.pi / 4 else if k = "p" then 2⁻¹ else 1
    let E : HeadInterpretation ℝ := { (HeadInterpretation.none (α := ℝ)) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi04_03_07Rule003ExtractNestedPowerMagnitude.conditions ∧ TermIsDefined I P env rubi04_03_07Rule003ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_03_07Rule003ExtractNestedPowerMagnitude, rubi04_03_07Rule003FunctionTimesTanPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.ofReal_div, Complex.sin_pi_div_two,
    Real.sin_pi_div_two, Real.tan_pi_div_four, Real.cos_pi_div_four, Complex.tan, RealFunctions.sec, ComplexFunctions.sec,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers]

theorem rubi04_03_07Rule003ExtractNestedPowerMagnitude_holds_complex :
    rubi04_03_07Rule003ExtractNestedPowerMagnitude.HoldsForAllExponentsWithHeads rubi04_03_07Rule003ExtractNestedPowerMagnitude.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule003ExtractNestedPowerMagnitude.heads], fun E _ => ?_⟩
  exact weighted_nested_trig_magnitude_holds (InterpretationLaws.complexWithHeads E)
    (MagnitudePowerTransfer.complex_with_heads E) (.fn "u" (.args [v "x"])) (nestedTrigMagnitudeBase .tan)

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if k = "p" then 2⁻¹ else 1
    let E : HeadInterpretation ℂ := { (HeadInterpretation.none (α := ℂ)) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P env rubi04_03_07Rule003ExtractNestedPowerMagnitude.conditions ∧ TermIsDefined I P env rubi04_03_07Rule003ExtractNestedPowerMagnitude.body := by
  have hc : Complex.cos ((Real.pi : ℂ) / 4) ≠ 0 := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos]
    simp [Real.cos_pi_div_four]
  have ht : Complex.tan ((Real.pi : ℂ) / 4) = 1 := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_tan]
    simp [Real.tan_pi_div_four]
  norm_num [rubi04_03_07Rule003ExtractNestedPowerMagnitude, rubi04_03_07Rule003FunctionTimesTanPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.ofReal_div, Complex.sin_pi_div_two,
    Real.sin_pi_div_two, Real.tan_pi_div_four, Real.cos_pi_div_four, hc, ht, RealFunctions.sec, ComplexFunctions.sec,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers]

end OSR.Rubi
