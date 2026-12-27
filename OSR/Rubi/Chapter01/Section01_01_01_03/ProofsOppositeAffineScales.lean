module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.OppositeAffineChart

@[expose] public section

/-! # Opposite charts for affine normalizations over ℂ

Replace `U/K` by `−U/K` in the recursive integral and divide the original
power by the new power. The quotient is locally constant, even for noninteger
orders. The original chart and the opposite chart cover the source domain.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "c") (.int (-1))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "c") (.int (-1))))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  priority := 200247
  description := "RUBI 1.1.1.3 #63: opposite affine chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:63" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#63"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "c") (.int (-1)))))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]

noncomputable def rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads (fun e => e "c") "d" "n"
    (fun e => -1 * (e "c")⁻¹)

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine_holds_off_all_cuts

def rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1))))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  priority := 200249
  description := "RUBI 1.1.1.3 #65: opposite affine chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:65" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#65"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]

noncomputable def rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.heads (fun e => e "c") "d" "n"
    (fun e => (-1 * e "b") * (e "b" * e "c" + -1 * (e "a" * e "d"))⁻¹)

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts

def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int (-1))))) (.var "p"))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  priority := 200251
  description := "RUBI 1.1.1.3 #67: opposite affine chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:67" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#67"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0)]

noncomputable def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.heads (fun e => e "e") "f" "p"
    (fun e => (-1 * e "b") * (e "b" * e "e" + -1 * (e "a" * e "f"))⁻¹)

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts

def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1))))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  priority := 200252
  description := "RUBI 1.1.1.3 #68: opposite affine chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:68" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#68"
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]

noncomputable def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.heads (fun e => e "c") "d" "n"
    (fun e => (-1 * e "b") * (e "b" * e "c" + -1 * (e "a" * e "d"))⁻¹)

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts

noncomputable def oppositeAffineEnv (scaled direct : Bool) : String → ℂ :=
  let β : ℂ := if direct then 1 else 2
  fun
  | "c" => if scaled then Complex.I else 2
  | "d" => if scaled then -β * Complex.I else 1
  | "e" => if scaled then 2 else Complex.I
  | "f" => if scaled then 1 else -β * Complex.I
  | "n" => if scaled then 1 / 2 else 1 / 3
  | "p" => if scaled then 1 / 3 else 1 / 2
  | "m" => 1 / 5
  | _ => 1

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv true false) 1 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv true false) "x" 1)
      (rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine]
    norm_num [rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting, evalWithPowers, Complex.mem_slitPlane_iff,
        oppositeAffineEnv, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine]

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv true true) 3 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv true true) "x" 3)
      (rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine]
    norm_num [rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting, evalWithPowers, Complex.mem_slitPlane_iff,
        oppositeAffineEnv, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine]
    norm_num [Complex.normSq_apply]

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv false true) 3 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv false true) "x" 3)
      (rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine]
    norm_num [rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting, evalWithPowers, Complex.mem_slitPlane_iff,
        oppositeAffineEnv, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine]
    norm_num [Complex.normSq_apply]

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv true true) 3 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv true true) "x" 3)
      (rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine]
    norm_num [rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting, evalWithPowers, Complex.mem_slitPlane_iff,
        oppositeAffineEnv, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Function.update]
  · integral_cut_point_values [oppositeAffineEnv, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine]
    norm_num [Complex.normSq_apply]

/-- The 4.17.3 record uses the same chart as the 4.16 record. -/
def rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine"
  legacyId := rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.legacyId
  shape := .antiderivRec
  x := "x"
  body := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.body
  result := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.result
  integrals := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.integrals
  independent := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.independent
  offCutComplex := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.offCutComplex
  priority := 200178
  description := "Rubi 4.17.3.0 1.1.1.3 #75: opposite affine chart over ℂ"
  provenance := rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.provenance
  conditions := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.conditions

noncomputable def rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine_holds_off_all_cuts

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv true false) 1 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv true false) "x" 1)
      (rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane :=
  rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine_crosses_old_cut

/-- The 4.17.3 record uses the same chart as the 4.16 record. -/
def rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine"
  legacyId := rubi01_01_01_03Rule077ThreeLinearPowersRewriting.legacyId
  shape := .antiderivRec
  x := "x"
  body := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.body
  result := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.result
  integrals := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.integrals
  independent := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.independent
  offCutComplex := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.offCutComplex
  priority := 200180
  description := "Rubi 4.17.3.0 1.1.1.3 #77: opposite affine chart over ℂ"
  provenance := rubi01_01_01_03Rule077ThreeLinearPowersRewriting.provenance
  conditions := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.conditions

noncomputable def rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Rule077ThreeLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv true true) 3 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv true true) "x" 3)
      (rubi01_01_01_03Rule077ThreeLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane :=
  rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut

/-- The 4.17.3 record uses the same chart as the 4.16 record. -/
def rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine"
  legacyId := rubi01_01_01_03Rule079ThreeLinearPowersRewriting.legacyId
  shape := .antiderivRec
  x := "x"
  body := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.body
  result := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.result
  integrals := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.integrals
  independent := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.independent
  offCutComplex := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.offCutComplex
  priority := 200182
  description := "Rubi 4.17.3.0 1.1.1.3 #79: opposite affine chart over ℂ"
  provenance := rubi01_01_01_03Rule079ThreeLinearPowersRewriting.provenance
  conditions := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.conditions

noncomputable def rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Rule079ThreeLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv false true) 3 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv false true) "x" 3)
      (rubi01_01_01_03Rule079ThreeLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane :=
  rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut

/-- The 4.17.3 record uses the same chart as the 4.16 record. -/
def rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine : CalculusRule where
  id := "integration.rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine"
  legacyId := rubi01_01_01_03Rule080ThreeLinearPowersRewriting.legacyId
  shape := .antiderivRec
  x := "x"
  body := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.body
  result := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.result
  integrals := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.integrals
  independent := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.independent
  offCutComplex := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.offCutComplex
  priority := 200183
  description := "Rubi 4.17.3.0 1.1.1.3 #80: opposite affine chart over ℂ"
  provenance := rubi01_01_01_03Rule080ThreeLinearPowersRewriting.provenance
  conditions := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.conditions

noncomputable def rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine_holds_off_all_cuts

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine
      (rubi01_01_01_03Rule080ThreeLinearPowersRewriting.offCutComplex.head!) (oppositeAffineEnv true true) 3 ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
      (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (oppositeAffineEnv true true) "x" 3)
      (rubi01_01_01_03Rule080ThreeLinearPowersRewritingOppositeAffine.offCutComplex.head!) ∈ Complex.slitPlane :=
  rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine_crosses_old_cut

end OSR.Rubi
