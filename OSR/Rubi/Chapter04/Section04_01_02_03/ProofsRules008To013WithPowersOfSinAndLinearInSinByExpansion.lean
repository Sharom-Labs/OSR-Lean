module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Sine
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0))]
  priority := 13796
  description := "RUBI 4.1.2.3 #8"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#8"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents_second_proof : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.Holds .real := by
  refine two_integral_expansion_holds_with_definedness rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.body (rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.integrals[0]!).2 (rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions[1]! ∈ rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g1
  have g3 := hc _ (show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions[2]! ∈ rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g3
  have g4 := hc _ (show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions[3]! ∈ rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*Real.sin (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*Real.sin (env "e") ≠ 0 := by tauto
  have pos := Toolkit.sine_radicand_pos g1 guard nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*Real.sin (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*Real.sin (env "e"+env "f"*v)) t := by
      fun_prop
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, im]
    generalize Real.sin (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    have hn : env "c"+S*env "d" ≠ 0 := by rwa [mul_comm S]
    field_simp [*]
    grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body (rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[1]! ∈ rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  normalise [rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "g" * (Real.sin ((env "e" + (env "f" * w))))))
  have sq1 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body (rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  have g2 := guards _ (show rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[1]! ∈ rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  normalise [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

section
open OSR OSR.Toolkit

theorem rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.Holds .real := by
  show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerateCopy.Holds .real
  exact rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents_second_proof

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn3 : I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn2
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination g * h)
  have hn4 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn3)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero H8 hn4))
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H10 (by linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn7 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn4)) (hn6)
  refine ⟨⟨⟨⟨H8, H9⟩, hn5⟩, H9, H8, hn7⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn4)
  have hn8 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * c + -1 * (-(b * X1) + X3 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H5, H8⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H10 hn6
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination g * h)
  have hn10 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H4) (hn8)
  have hn11 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) ((L.root_ne_zero H10 hn10))
  have hn12 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H12 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2) * h)
  have hn13 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (hn12)
  refine ⟨⟨⟨⟨H10, H11⟩, hn11⟩, H10, H11, hn13⟩, ⟨H8, mul_ne_zero (H8) (H4)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hx2 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn10)
  have hn14 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn12 (by linear_combination h)
  have hs1 := L.root_sq _ H10
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H5⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2) * h)
  have hn2 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn4 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H8 (by linear_combination (I.sin (e + f * x) * (c + d * I.sin (e + f * x))) * h)
  have hn5 : I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn3) (hn4)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn5⟩, ⟨mul_ne_zero (H5) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hs1 := L.root_sq _ H7
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * c + -1 * (-(b * X1) + X2 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate) rfl [(.or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)))]
    (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents
