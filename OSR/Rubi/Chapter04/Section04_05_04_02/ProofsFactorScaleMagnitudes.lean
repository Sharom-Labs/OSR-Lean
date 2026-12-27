module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules045To048
public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Factor the scale magnitude in secant and cosecant powers with quadratic weights -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

abbrev quadraticWeightTrig (op : UnaryOperation) : Expr :=
  .app1 op (add (v "e") (mul (v "f") (v "x")))

abbrev nestedQuadraticWeightTrig (op : UnaryOperation) : Expr :=
  .pow (mul (v "d") (quadraticWeightTrig op)) (v "p")

abbrev quadraticTrigWeight (op : UnaryOperation) (withLinearTerm : Bool) : Expr :=
  let T := quadraticWeightTrig op
  let constantPart := if withLinearTerm then add (v "A") (mul (v "B") T) else v "A"
  add constantPart (mul (v "C") (sqExpr T))

private theorem factor_scale_magnitude_with_two_weights {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) (U W V : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (mul (mul U (.pow (mul (v "c") W) (v "n"))) V)
      (mul (.pow (magnitude (v "c")) (v "n")) (v "I1"))
      [("I1", mul (mul U (normalized (v "c") W (v "n"))) V)] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨⟨hu, hw, hm⟩, hv⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hm
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "c")) (env "n"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨hu, ⟨⟨hw, ⟨⟨hw, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hw, S.absDefined _⟩, hb⟩⟩, hv⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  rw [zero_add, ← mul_assoc _ (_ * _) _, mul_left_comm, he]

/-- Extract the scale magnitude and leave the two weights and nested power phase unchanged. -/
def rubi04_05_04_02Rule045FactorScaleMagnitude : CalculusRule :=
  { rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting with
    id := "integration.rubi04_05_04_02Rule045FactorScaleMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):45"
    result := mul (.pow (magnitude (v "c")) (v "n")) (v "I1")
    integrals := [("I1", mul (mul (.pow (base "a" "b" (quadraticWeightTrig .sec)) (v "m"))
      (normalized (v "c") (nestedQuadraticWeightTrig .sec) (v "n"))) (quadraticTrigWeight .sec true))]
    offCutComplex := []
    conditions := [] }

theorem rubi04_05_04_02Rule045FactorScaleMagnitude_holds_real :
    rubi04_05_04_02Rule045FactorScaleMagnitude.HoldsForAllExponents .real :=
  factor_scale_magnitude_with_two_weights InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (quadraticWeightTrig .sec)) (v "m")) (nestedQuadraticWeightTrig .sec) (quadraticTrigWeight .sec true)

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then 0
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_05_04_02Rule045FactorScaleMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_02Rule045FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule045FactorScaleMagnitude, rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

theorem rubi04_05_04_02Rule045FactorScaleMagnitude_holds_complex :
    rubi04_05_04_02Rule045FactorScaleMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  factor_scale_magnitude_with_two_weights InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (quadraticWeightTrig .sec)) (v "m")) (nestedQuadraticWeightTrig .sec) (quadraticTrigWeight .sec true)

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then 0
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_04_02Rule045FactorScaleMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_02Rule045FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule045FactorScaleMagnitude, rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

/-- Extract the scale magnitude and leave the two weights and nested power phase unchanged. -/
def rubi04_05_04_02Rule046FactorScaleMagnitude : CalculusRule :=
  { rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting with
    id := "integration.rubi04_05_04_02Rule046FactorScaleMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):46"
    result := mul (.pow (magnitude (v "c")) (v "n")) (v "I1")
    integrals := [("I1", mul (mul (.pow (base "a" "b" (quadraticWeightTrig .csc)) (v "m"))
      (normalized (v "c") (nestedQuadraticWeightTrig .csc) (v "n"))) (quadraticTrigWeight .csc true))]
    offCutComplex := []
    conditions := [] }

theorem rubi04_05_04_02Rule046FactorScaleMagnitude_holds_real :
    rubi04_05_04_02Rule046FactorScaleMagnitude.HoldsForAllExponents .real :=
  factor_scale_magnitude_with_two_weights InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (quadraticWeightTrig .csc)) (v "m")) (nestedQuadraticWeightTrig .csc) (quadraticTrigWeight .csc true)

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then Real.pi / 2
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_05_04_02Rule046FactorScaleMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_02Rule046FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule046FactorScaleMagnitude, rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

theorem rubi04_05_04_02Rule046FactorScaleMagnitude_holds_complex :
    rubi04_05_04_02Rule046FactorScaleMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  factor_scale_magnitude_with_two_weights InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (quadraticWeightTrig .csc)) (v "m")) (nestedQuadraticWeightTrig .csc) (quadraticTrigWeight .csc true)

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then (Real.pi : ℂ) / 2
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_04_02Rule046FactorScaleMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_02Rule046FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule046FactorScaleMagnitude, rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

/-- Extract the scale magnitude and leave the two weights and nested power phase unchanged. -/
def rubi04_05_04_02Rule047FactorScaleMagnitude : CalculusRule :=
  { rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting with
    id := "integration.rubi04_05_04_02Rule047FactorScaleMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):47"
    result := mul (.pow (magnitude (v "c")) (v "n")) (v "I1")
    integrals := [("I1", mul (mul (.pow (base "a" "b" (quadraticWeightTrig .sec)) (v "m"))
      (normalized (v "c") (nestedQuadraticWeightTrig .sec) (v "n"))) (quadraticTrigWeight .sec false))]
    offCutComplex := []
    conditions := [] }

theorem rubi04_05_04_02Rule047FactorScaleMagnitude_holds_real :
    rubi04_05_04_02Rule047FactorScaleMagnitude.HoldsForAllExponents .real :=
  factor_scale_magnitude_with_two_weights InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (quadraticWeightTrig .sec)) (v "m")) (nestedQuadraticWeightTrig .sec) (quadraticTrigWeight .sec false)

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then 0
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_05_04_02Rule047FactorScaleMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_02Rule047FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule047FactorScaleMagnitude, rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

theorem rubi04_05_04_02Rule047FactorScaleMagnitude_holds_complex :
    rubi04_05_04_02Rule047FactorScaleMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  factor_scale_magnitude_with_two_weights InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (quadraticWeightTrig .sec)) (v "m")) (nestedQuadraticWeightTrig .sec) (quadraticTrigWeight .sec false)

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then 0
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_04_02Rule047FactorScaleMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_02Rule047FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule047FactorScaleMagnitude, rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

/-- Extract the scale magnitude and leave the two weights and nested power phase unchanged. -/
def rubi04_05_04_02Rule048FactorScaleMagnitude : CalculusRule :=
  { rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting with
    id := "integration.rubi04_05_04_02Rule048FactorScaleMagnitude"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):48"
    result := mul (.pow (magnitude (v "c")) (v "n")) (v "I1")
    integrals := [("I1", mul (mul (.pow (base "a" "b" (quadraticWeightTrig .csc)) (v "m"))
      (normalized (v "c") (nestedQuadraticWeightTrig .csc) (v "n"))) (quadraticTrigWeight .csc false))]
    offCutComplex := []
    conditions := [] }

theorem rubi04_05_04_02Rule048FactorScaleMagnitude_holds_real :
    rubi04_05_04_02Rule048FactorScaleMagnitude.HoldsForAllExponents .real :=
  factor_scale_magnitude_with_two_weights InterpretationLaws.real MagnitudePowerTransfer.real
    (.pow (base "a" "b" (quadraticWeightTrig .csc)) (v "m")) (nestedQuadraticWeightTrig .csc) (quadraticTrigWeight .csc false)

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then Real.pi / 2
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_05_04_02Rule048FactorScaleMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_02Rule048FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule048FactorScaleMagnitude, rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

theorem rubi04_05_04_02Rule048FactorScaleMagnitude_holds_complex :
    rubi04_05_04_02Rule048FactorScaleMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  factor_scale_magnitude_with_two_weights InterpretationLaws.complex MagnitudePowerTransfer.complex
    (.pow (base "a" "b" (quadraticWeightTrig .csc)) (v "m")) (nestedQuadraticWeightTrig .csc) (quadraticTrigWeight .csc false)

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then (Real.pi : ℂ) / 2
      else if k = "c" ∨ k = "d" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_05_04_02Rule048FactorScaleMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_02Rule048FactorScaleMagnitude.body := by
  norm_num [rubi04_05_04_02Rule048FactorScaleMagnitude, rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Real.sin_pi_div_two, Complex.sin_pi_div_two,
    RealFunctions.sec, ComplexFunctions.sec, RealFunctions.csc, ComplexFunctions.csc, Real.rpow_one, Complex.cpow_one]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
