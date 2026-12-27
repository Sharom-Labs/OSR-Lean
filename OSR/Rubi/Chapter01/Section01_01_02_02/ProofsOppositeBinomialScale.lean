module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules008To040
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.OppositeBinomialChart
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # The opposite chart for the first binomial power -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

/-- Normalize the first base by `-a` instead of `a` on the old cut. -/
def rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial : CalculusRule where
  id := "integration.rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1))))) (.var "p"))))]
  independent := ["c", "m", "a", "b", "p"]
  priority := 200460
  description := "RUBI 1.1.2.2 #41: opposite binomial chart over ℂ"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:41" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m#41"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]

noncomputable def rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial_holds_complex :
    rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial.heads .complex := .of_off_all_cuts (by decide) <| by
  opposite_binomial_chart rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial.heads
    (fun _ _ z => z ^ 2)

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial (rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.offCutComplex.head!) oppositeBinomialEnv 1 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update oppositeBinomialEnv "x" 1)
      (rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeBinomialEnv, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial]
    norm_num [rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting, evalWithPowers, Complex.mem_slitPlane_iff, oppositeBinomialEnv,
      Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeBinomialEnv, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingOppositeBinomial]

end OSR.Rubi
