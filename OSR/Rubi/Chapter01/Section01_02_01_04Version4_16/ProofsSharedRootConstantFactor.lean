module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Zero-slope charts for linear powers in shared-root rewrites -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At zero slope the first power is constant; no root-sharing equation is needed. -/
def rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:3"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.body
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
    (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]
  independent := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.var "e") (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.4 #3: extract the constant first power"
  provenance := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.reduction_holds_of_factor_values L (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hc ⊢
  refine ⟨P.pow (env "d") (env "m"), Filter.Eventually.of_forall fun x hx => ?_⟩
  read_rule at hc hx ⊢
  rw [hc, zero_mul, add_zero] at hx ⊢
  exact ⟨⟨hx.1.2, hx.2⟩, hx.1.1, by rw [mul_assoc]⟩

theorem rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower_holds_real : rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "d" ∨ k = "f" then 1 else if k = "m" ∨ k = "p" then 1/2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower.body := by
  norm_num [rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im]

theorem rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower_holds_complex : rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "d" ∨ k = "f" then 1 else if k = "m" ∨ k = "p" then 1/2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower.body := by
  norm_num [rubi01_02_01_04Version4_16Rule003ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im]

/-- At zero slope the first power is constant; no root-sharing equation is needed. -/
def rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:7"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.body
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
    (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]
  independent := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.var "e") (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.4 #7: extract the constant first power"
  provenance := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.reduction_holds_of_factor_values L (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting] at hc ⊢
  refine ⟨P.pow (env "d") (env "m"), Filter.Eventually.of_forall fun x hx => ?_⟩
  read_rule at hc hx ⊢
  rw [hc, zero_mul, add_zero] at hx ⊢
  exact ⟨⟨hx.1.2, hx.2⟩, hx.1.1, by rw [mul_assoc]⟩

theorem rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower_holds_real : rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "d" ∨ k = "f" then 1 else if k = "m" ∨ k = "p" then 1/2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower.body := by
  norm_num [rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im]

theorem rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower_holds_complex : rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "d" ∨ k = "f" then 1 else if k = "m" ∨ k = "p" then 1/2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower.body := by
  norm_num [rubi01_02_01_04Version4_16Rule007ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im]

/-- At zero slope the first power is constant; no root-sharing equation is needed. -/
def rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:44"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]
  independent := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.independent
  conditions := [.eq (.var "e") (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.priority
  description := "RUBI 1.2.1.4 #44: extract the constant first power"
  provenance := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.reduction_holds_of_factor_values L (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc ⊢
  refine ⟨P.pow (env "d") (env "m"), Filter.Eventually.of_forall fun x hx => ?_⟩
  read_rule at hc hx ⊢
  rw [hc, zero_mul, add_zero] at hx ⊢
  exact ⟨⟨hx.1.2, hx.2⟩, hx.1.1, by rw [mul_assoc]⟩

theorem rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower_holds_real : rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "d" ∨ k = "f" then 1 else if k = "m" ∨ k = "p" then 1/2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower.body := by
  norm_num [rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im]

theorem rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower_holds_complex : rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "d" ∨ k = "f" then 1 else if k = "m" ∨ k = "p" then 1/2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower.body := by
  norm_num [rubi01_02_01_04Version4_16Rule044ExtractConstantSharedRootPower, rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im]

end OSR.Rubi
