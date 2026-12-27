module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.OppositeAffineChart

@[expose] public section

/-! # Opposite charts for two linear powers

The new recursive integrand uses the negative of the normalized affine base.
The ratio of the original and new powers has zero logarithmic derivative.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1))))) (.var "n"))))]
  independent := ["b", "m", "c", "d", "n"]
  priority := 200080
  description := "RUBI 1.1.1.2 #28: opposite affine chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:28" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#28"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]

noncomputable def rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine.heads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) <| by
  opposite_affine_chart rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine.heads (fun e => e "c") "d" "n"
    (fun e => -1 * (e "c")⁻¹)

/-- Parameters witnessing a negative original normalized base with source powers off their cuts. -/
noncomputable def oppositeTwoLinearEnv (monomial determinant : Bool) : String → ℂ
  | "b" => if monomial then Complex.I else 1
  | "c" => Complex.I
  | "d" => if monomial then 2 * Complex.I else if determinant then -Complex.I else -2 * Complex.I
  | "m" => if monomial then 1 / 2 else 1 / 5
  | "n" => if monomial then 1 / 3 else 1 / 2
  | _ => 1

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine (rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.offCutComplex.head!) (oppositeTwoLinearEnv false false) 1 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeTwoLinearEnv false false) "x" 1)
      (rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeTwoLinearEnv, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine]
    norm_num [rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting, evalWithPowers, Complex.mem_slitPlane_iff,
      oppositeTwoLinearEnv, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeTwoLinearEnv, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingOppositeAffine]

def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "b") (.int (-1))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "b") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["b", "m", "c", "d", "n"]
  priority := 200081
  description := "RUBI 1.1.1.2 #29: opposite affine chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:29" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#29"
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "b") (.int (-1)))))]
  conditions := [.ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]

noncomputable def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine.heads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) <| by
  opposite_affine_chart rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine.heads (fun _ => 0) "b" "m"
    (fun e => (e "d" * (e "c")⁻¹) * (e "b")⁻¹)

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine (rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.offCutComplex.head!) (oppositeTwoLinearEnv true false) 1 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeTwoLinearEnv true false) "x" 1)
      (rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeTwoLinearEnv, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine]
    norm_num [rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting, evalWithPowers, Complex.mem_slitPlane_iff,
      oppositeTwoLinearEnv, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeTwoLinearEnv, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingOppositeAffine]

def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1))))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  priority := 200104
  description := "RUBI 1.1.1.2 #32: opposite affine chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:32" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#32"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]

noncomputable def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine.heads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) <| by
  opposite_affine_chart rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine.heads (fun e => e "c") "d" "n"
    (fun e => (-1 * e "b") * (e "b" * e "c" + -1 * (e "a" * e "d"))⁻¹)

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine (rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.offCutComplex.head!) (oppositeTwoLinearEnv false true) 3 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeTwoLinearEnv false true) "x" 3)
      (rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeTwoLinearEnv, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine]
    norm_num [rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting, evalWithPowers, Complex.mem_slitPlane_iff,
      oppositeTwoLinearEnv, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeTwoLinearEnv, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOppositeAffine]
    norm_num [Complex.normSq_apply]

end OSR.Rubi
