module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Opposite charts for affine normalizations over ℂ

Replace `U/K` by `−U/K` in the recursive integral and divide the original
power by the new power. The quotient is locally constant, even for noninteger
orders. The original chart and the opposite chart cover the source domain.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

-- The two powers have the same logarithmic derivative: the variable factor
-- of both bases is the same affine function, and the scale is constant.
local macro "opposite_affine_chart" r:ident heads:ident a:term:max b:term:max q:term:max scale:term : tactic => `(tactic| (
  refine holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, $heads:ident]) ?_ (.inl rfl) ?_
  · intro E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    have he' : e = ($r:ident).offCutComplex.head! := by simpa [$r:ident] using he
    subst e
    slope_values [$r:ident] at hc
    refine ⟨hF.mono fun z hz => ?_, ?_⟩
    · simp only [$r:ident, List.head!]
      slope_values [$r:ident]
      grind
    · have hSlope : env ($b) ≠ 0 := by tauto
      have hScale : ($scale : (String → ℂ) → ℂ) env ≠ 0 := by dsimp; grind
      refine ((hasNonzeroDerivativeNear_affine_of_slope_ne_zero (A := env ($a)) hSlope).const_mul
        hScale).congr fun z => ?_
      simp only [$r:ident, List.head!]
      slope_values [$r:ident]
      ring
  · intro E
    have L := InterpretationLaws.complexWithHeads E
    have hB := restrictedIntegrandHasValueAndPowers_complex E ($r:ident).conditions ($r:ident).body
      ($r:ident).offCutComplex [] [(($r:ident).offCutComplex.head!, .var ($q))] (by simp [$r:ident])
    refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
    have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, $r:ident, List.head!] at hz
    slope_values [$r:ident] at hc hF hz ⊢
    have hU : (PowerExtension.complexWithHeads E).powDefined (env ($a) + env ($b) * x) (env ($q)) := by first | exact hF.1.2 | exact hF.2
    have hU0 := L.pow.ne_zero _ _ hU
    refine ⟨by grind, by grind, by ring, ?_⟩
    have hNew := L.pow_ne hz
    generalize (PowerExtension.complexWithHeads E).pow _ (env ($q)) = y at hNew ⊢
    field_simp))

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

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingOppositeAffine.heads "c" "d" "n"
    (fun e => -1 * (e "c")⁻¹)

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

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingOppositeAffine.heads "c" "d" "n"
    (fun e => (-1 * e "b") * (e "b" * e "c" + -1 * (e "a" * e "d"))⁻¹)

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

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingOppositeAffine.heads "e" "f" "p"
    (fun e => (-1 * e "b") * (e "b" * e "e" + -1 * (e "a" * e "f"))⁻¹)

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

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.heads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine .complex := by
  opposite_affine_chart rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingOppositeAffine.heads "c" "d" "n"
    (fun e => (-1 * e "b") * (e "b" * e "c" + -1 * (e "a" * e "d"))⁻¹)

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

end OSR.Rubi
