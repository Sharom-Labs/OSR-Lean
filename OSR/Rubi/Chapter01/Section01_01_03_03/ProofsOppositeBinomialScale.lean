module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules004To067
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.OppositeBinomialChart
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # The opposite chart for the first binomial power -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

/-- `rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial`, with the condition in the older form: the power has a value off the cut only. -/
def rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers : CalculusRule where
  id := "integration.rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  priority := 201185
  description := "RUBI 1.1.3.3 #52: opposite binomial chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:52" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#52"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .or (.ne (.var "n") (.int 0)) oppositeBinomialConstant]

noncomputable def rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers.heads : List HeadSemantics := []

theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers_holds_complex :
    rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers.HoldsOffAllCutsWithHeads rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers.heads .complex := by
  opposite_binomial_chart rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers.heads
    (fun E env z => (PowerExtension.complexWithHeads E).pow z (env "n"))

theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers (rubi01_01_03_03Rule067TwoBinomialPowersRewriting.offCutComplex.head!) oppositeBinomialEnv 1 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update oppositeBinomialEnv "x" 1)
      (rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeBinomialEnv, rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers]
    norm_num [rubi01_01_03_03Rule067TwoBinomialPowersRewriting, evalWithPowers, Complex.mem_slitPlane_iff, oppositeBinomialEnv,
      Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeBinomialEnv, rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers]

/-- With zero carrier order, the constant normalized base `-1` is still covered. -/
theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers_zero_carrier_order :
    IntegralCutPointInstance rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers (rubi01_01_03_03Rule067TwoBinomialPowersRewriting.offCutComplex.head!)
      (Function.update oppositeBinomialEnv "n" 0) 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [oppositeBinomialEnv, rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers]
  all_goals norm_num [oppositeBinomialConstant, rubi01_01_03_03Rule067TwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    oppositeBinomialEnv, Function.update]

/-- Normalize the first base by `-a` instead of `a` on the old cut. -/
def rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial : CalculusRule :=
  { rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers with
    id := "integration.rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial"
    conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .or (.ne (.var "n") (.int 0))
      (.offCutComplex (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1))))))] }

noncomputable def rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial_holds_complex :
    rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers.conditions) (by decide) (by simp [rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers.heads])
    rubi01_01_03_03Rule067TwoBinomialPowersRewritingOppositeBinomial.withDefinedPowers_holds_complex

end OSR.Rubi
