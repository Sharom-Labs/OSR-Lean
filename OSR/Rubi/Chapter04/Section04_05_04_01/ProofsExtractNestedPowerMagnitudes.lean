module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules028To031
public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Extract constant magnitudes from nested trigonometric powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Extract the magnitude of the outer constant; keep the original outer phase. -/
def rubi04_05_04_01Rule028ExtractNestedPowerMagnitude : CalculusRule where
  id := "integration.rubi04_05_04_01Rule028ExtractNestedPowerMagnitude"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):28"
  shape := .antiderivRec; x := "x"
  body := rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting.body
  result := mul (.pow (magnitude (.var "a")) (.var "m")) (v "I1")
  integrals := [("I1", mul (normalized (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting.independent
  conditions := []
  priority := rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting.priority
  description := "RUBI 4.5.4.1 #28: extract the outer constant magnitude"
  provenance := rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting.provenance

private theorem rubi04_05_04_01Rule028ExtractNestedPowerMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi04_05_04_01Rule028ExtractNestedPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_05_04_01Rule028ExtractNestedPowerMagnitude, rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting, normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨⟨hinner, hpow⟩, hw⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "a")) (env "m"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨⟨⟨⟨hinner, ⟨⟨hinner, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hinner, S.absDefined _⟩, hb⟩⟩, hw⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  simp only [zero_add, ← mul_assoc, he]

theorem rubi04_05_04_01Rule028ExtractNestedPowerMagnitude_holds_real : rubi04_05_04_01Rule028ExtractNestedPowerMagnitude.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule028ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi04_05_04_01Rule028ExtractNestedPowerMagnitude_holds_complex : rubi04_05_04_01Rule028ExtractNestedPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule028ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

/-- Extract the magnitude of the outer constant; keep the original outer phase. -/
def rubi04_05_04_01Rule029ExtractNestedPowerMagnitude : CalculusRule where
  id := "integration.rubi04_05_04_01Rule029ExtractNestedPowerMagnitude"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):29"
  shape := .antiderivRec; x := "x"
  body := rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting.body
  result := mul (.pow (magnitude (.var "a")) (.var "m")) (v "I1")
  integrals := [("I1", mul (normalized (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting.independent
  conditions := []
  priority := rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting.priority
  description := "RUBI 4.5.4.1 #29: extract the outer constant magnitude"
  provenance := rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting.provenance

private theorem rubi04_05_04_01Rule029ExtractNestedPowerMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi04_05_04_01Rule029ExtractNestedPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_05_04_01Rule029ExtractNestedPowerMagnitude, rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting, normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨⟨hinner, hpow⟩, hw⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "a")) (env "m"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨⟨⟨⟨hinner, ⟨⟨hinner, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hinner, S.absDefined _⟩, hb⟩⟩, hw⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  simp only [zero_add, ← mul_assoc, he]

theorem rubi04_05_04_01Rule029ExtractNestedPowerMagnitude_holds_real : rubi04_05_04_01Rule029ExtractNestedPowerMagnitude.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule029ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi04_05_04_01Rule029ExtractNestedPowerMagnitude_holds_complex : rubi04_05_04_01Rule029ExtractNestedPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule029ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

/-- Extract the magnitude of the outer constant; keep the original outer phase. -/
def rubi04_05_04_01Rule030ExtractNestedPowerMagnitude : CalculusRule where
  id := "integration.rubi04_05_04_01Rule030ExtractNestedPowerMagnitude"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):30"
  shape := .antiderivRec; x := "x"
  body := rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting.body
  result := mul (.pow (magnitude (.var "a")) (.var "m")) (v "I1")
  integrals := [("I1", mul (normalized (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting.independent
  conditions := []
  priority := rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting.priority
  description := "RUBI 4.5.4.1 #30: extract the outer constant magnitude"
  provenance := rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting.provenance

private theorem rubi04_05_04_01Rule030ExtractNestedPowerMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi04_05_04_01Rule030ExtractNestedPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_05_04_01Rule030ExtractNestedPowerMagnitude, rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting, normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨⟨hinner, hpow⟩, hw⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "a")) (env "m"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨⟨⟨⟨hinner, ⟨⟨hinner, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hinner, S.absDefined _⟩, hb⟩⟩, hw⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  simp only [zero_add, ← mul_assoc, he]

theorem rubi04_05_04_01Rule030ExtractNestedPowerMagnitude_holds_real : rubi04_05_04_01Rule030ExtractNestedPowerMagnitude.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule030ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi04_05_04_01Rule030ExtractNestedPowerMagnitude_holds_complex : rubi04_05_04_01Rule030ExtractNestedPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule030ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

/-- Extract the magnitude of the outer constant; keep the original outer phase. -/
def rubi04_05_04_01Rule031ExtractNestedPowerMagnitude : CalculusRule where
  id := "integration.rubi04_05_04_01Rule031ExtractNestedPowerMagnitude"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):31"
  shape := .antiderivRec; x := "x"
  body := rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting.body
  result := mul (.pow (magnitude (.var "a")) (.var "m")) (v "I1")
  integrals := [("I1", mul (normalized (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting.independent
  conditions := []
  priority := rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting.priority
  description := "RUBI 4.5.4.1 #31: extract the outer constant magnitude"
  provenance := rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting.provenance

private theorem rubi04_05_04_01Rule031ExtractNestedPowerMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi04_05_04_01Rule031ExtractNestedPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_05_04_01Rule031ExtractNestedPowerMagnitude, rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting, normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨⟨hinner, hpow⟩, hw⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "a")) (env "m"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨⟨⟨⟨hinner, ⟨⟨hinner, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hinner, S.absDefined _⟩, hb⟩⟩, hw⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  simp only [zero_add, ← mul_assoc, he]

theorem rubi04_05_04_01Rule031ExtractNestedPowerMagnitude_holds_real : rubi04_05_04_01Rule031ExtractNestedPowerMagnitude.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule031ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi04_05_04_01Rule031ExtractNestedPowerMagnitude_holds_complex : rubi04_05_04_01Rule031ExtractNestedPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule031ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then 0 else 1
    AllConditionsHold .real .real env rubi04_05_04_01Rule028ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_01Rule028ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule028ExtractNestedPowerMagnitude, rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    RealFunctions.sec, RealFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then 0 else 1
    AllConditionsHold .complex .complex env rubi04_05_04_01Rule028ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_01Rule028ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule028ExtractNestedPowerMagnitude, rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    ComplexFunctions.sec, ComplexFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then Real.pi / 2 else 1
    AllConditionsHold .real .real env rubi04_05_04_01Rule029ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_01Rule029ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule029ExtractNestedPowerMagnitude, rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    RealFunctions.sec, RealFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then Complex.ofReal (Real.pi / 2) else 1
    AllConditionsHold .complex .complex env rubi04_05_04_01Rule029ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_01Rule029ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule029ExtractNestedPowerMagnitude, rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    ComplexFunctions.sec, ComplexFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then 0 else 1
    AllConditionsHold .real .real env rubi04_05_04_01Rule030ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_01Rule030ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule030ExtractNestedPowerMagnitude, rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    RealFunctions.sec, RealFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then 0 else 1
    AllConditionsHold .complex .complex env rubi04_05_04_01Rule030ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_01Rule030ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule030ExtractNestedPowerMagnitude, rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    ComplexFunctions.sec, ComplexFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then Real.pi / 2 else 1
    AllConditionsHold .real .real env rubi04_05_04_01Rule031ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_05_04_01Rule031ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule031ExtractNestedPowerMagnitude, rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    RealFunctions.sec, RealFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then Complex.ofReal (Real.pi / 2) else 1
    AllConditionsHold .complex .complex env rubi04_05_04_01Rule031ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_05_04_01Rule031ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_05_04_01Rule031ExtractNestedPowerMagnitude, rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    ComplexFunctions.sec, ComplexFunctions.csc,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

end OSR.Rubi
