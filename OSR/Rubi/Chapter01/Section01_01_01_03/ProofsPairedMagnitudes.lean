module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors on the magnitude of their expanded product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer


/-- Keep the individual phases and combine the magnitudes at the shared exponent. -/
def rubi01_01_01_03Rule059CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_01_01_03Rule059CombinePairedMagnitudes"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:59"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (monomial "f" "p") (paired (base "a" "b" (v "x")) (base "c" "d" (v "x"))
    (product "a" "b" "c" "d" (v "x")) (v "m")))]
  independent := rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.independent
  conditions := [.eq (.var "m") (.var "n"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)]
  priority := rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.priority
  description := "RUBI 1.1.1.3 #59: merge the magnitudes of equally powered factors"
  provenance := rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting.provenance

private theorem rubi01_01_01_03Rule059CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_01_01_03Rule059CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule059CombinePairedMagnitudes, rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting, paired, phase, magnitude, base, product, monomial, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hu, hv⟩, hW⟩ := hF
  obtain ⟨he, hc⟩ := hc
  rw [← he] at hv ⊢
  have eq : env "a" * env "c" + env "b" * env "d" * x^2 =
      (env "a" + env "b"*x) * (env "c" + env "d"*x) := by
    linear_combination -x*hc
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, du⟩, ⟨⟨S.absDefined _, hv0⟩, dv⟩⟩,
    ⟨S.absDefined _, dz⟩⟩, ?_⟩
  rw [ee]
  ring

theorem rubi01_01_01_03Rule059CombinePairedMagnitudes_holds_real : rubi01_01_01_03Rule059CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule059CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" then -1 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "g" ∨ k = "b" then 1 else if k = "c" ∨ k = "a" then 2 else 0
    AllConditionsHold .real .real env rubi01_01_01_03Rule059CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Rule059CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_01_03Rule059CombinePairedMagnitudes, rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_01_01_03Rule059CombinePairedMagnitudes_holds_complex : rubi01_01_01_03Rule059CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule059CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" then -1 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "g" ∨ k = "b" then 1 else if k = "c" ∨ k = "a" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule059CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_01_03Rule059CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_01_03Rule059CombinePairedMagnitudes, rubi01_01_01_03Rule059TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

/-- Keep the individual phases and combine the magnitudes at the shared exponent. -/
def rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:51"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (monomial "f" "p") (paired (base "a" "b" (v "x")) (base "c" "d" (v "x"))
    (product "a" "b" "c" "d" (v "x")) (v "m")))]
  independent := rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.independent
  conditions := [.eq (.var "m") (.var "n"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)]
  priority := rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.priority
  description := "RUBI 1.1.1.3 #51: merge the magnitudes of equally powered factors"
  provenance := rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting.provenance

private theorem rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes, rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting, paired, phase, magnitude, base, product, monomial, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hu, hv⟩, hW⟩ := hF
  obtain ⟨he, hc⟩ := hc
  rw [← he] at hv ⊢
  have eq : env "a" * env "c" + env "b" * env "d" * x^2 =
      (env "a" + env "b"*x) * (env "c" + env "d"*x) := by
    linear_combination -x*hc
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, du⟩, ⟨⟨S.absDefined _, hv0⟩, dv⟩⟩,
    ⟨S.absDefined _, dz⟩⟩, ?_⟩
  rw [ee]
  ring

theorem rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes_holds_real : rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" then -1 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "g" ∨ k = "b" then 1 else if k = "c" ∨ k = "a" then 2 else 0
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes, rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes_holds_complex : rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" then -1 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "g" ∨ k = "b" then 1 else if k = "c" ∨ k = "a" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_01_03Version4_16Rule051CombinePairedMagnitudes, rubi01_01_01_03Version4_16Rule051TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
