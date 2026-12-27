module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules024To099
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
def rubi04_01_02_01Rule098ExtractNestedPowerMagnitude : CalculusRule where
  id := "integration.rubi04_01_02_01Rule098ExtractNestedPowerMagnitude"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:93"
  shape := .antiderivRec; x := "x"
  body := rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting.body
  result := mul (.pow (magnitude (.var "c")) (.var "n")) (v "I1")
  integrals := [("I1", mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (normalized (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.var "n")))]
  independent := rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting.independent
  conditions := []
  priority := rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting.priority
  description := "RUBI 4.1.2.1 #93: extract the outer constant magnitude"
  provenance := rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting.provenance

private theorem rubi04_01_02_01Rule098ExtractNestedPowerMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi04_01_02_01Rule098ExtractNestedPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_01_02_01Rule098ExtractNestedPowerMagnitude, rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting, normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hw, hinner, hpow⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "c")) (env "n"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨hw, ⟨⟨hinner, ⟨⟨hinner, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hinner, S.absDefined _⟩, hb⟩⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  rw [zero_add, mul_left_comm, he]

theorem rubi04_01_02_01Rule098ExtractNestedPowerMagnitude_holds_real : rubi04_01_02_01Rule098ExtractNestedPowerMagnitude.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule098ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi04_01_02_01Rule098ExtractNestedPowerMagnitude_holds_complex : rubi04_01_02_01Rule098ExtractNestedPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule098ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

/-- Extract the magnitude of the outer constant; keep the original outer phase. -/
def rubi04_01_02_01Rule099ExtractNestedPowerMagnitude : CalculusRule where
  id := "integration.rubi04_01_02_01Rule099ExtractNestedPowerMagnitude"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:94"
  shape := .antiderivRec; x := "x"
  body := rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting.body
  result := mul (.pow (magnitude (.var "c")) (.var "n")) (v "I1")
  integrals := [("I1", mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (normalized (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.var "n")))]
  independent := rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting.independent
  conditions := []
  priority := rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting.priority
  description := "RUBI 4.1.2.1 #94: extract the outer constant magnitude"
  provenance := rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting.provenance

private theorem rubi04_01_02_01Rule099ExtractNestedPowerMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi04_01_02_01Rule099ExtractNestedPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_01_02_01Rule099ExtractNestedPowerMagnitude, rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting, normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hw, hinner, hpow⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "c")) (env "n"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨hw, ⟨⟨hinner, ⟨⟨hinner, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hinner, S.absDefined _⟩, hb⟩⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  rw [zero_add, mul_left_comm, he]

theorem rubi04_01_02_01Rule099ExtractNestedPowerMagnitude_holds_real : rubi04_01_02_01Rule099ExtractNestedPowerMagnitude.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule099ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi04_01_02_01Rule099ExtractNestedPowerMagnitude_holds_complex : rubi04_01_02_01Rule099ExtractNestedPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule099ExtractNestedPowerMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then Real.pi / 2 else 1
    AllConditionsHold .real .real env rubi04_01_02_01Rule098ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_02_01Rule098ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_01_02_01Rule098ExtractNestedPowerMagnitude, rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then Complex.ofReal (Real.pi / 2) else 1
    AllConditionsHold .complex .complex env rubi04_01_02_01Rule098ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_02_01Rule098ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_01_02_01Rule098ExtractNestedPowerMagnitude, rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then 0 else 1
    AllConditionsHold .real .real env rubi04_01_02_01Rule099ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_02_01Rule099ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_01_02_01Rule099ExtractNestedPowerMagnitude, rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then 0 else 1
    AllConditionsHold .complex .complex env rubi04_01_02_01Rule099ExtractNestedPowerMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_02_01Rule099ExtractNestedPowerMagnitude.body := by
  norm_num [rubi04_01_02_01Rule099ExtractNestedPowerMagnitude, rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.ofReal_div]

end OSR.Rubi
