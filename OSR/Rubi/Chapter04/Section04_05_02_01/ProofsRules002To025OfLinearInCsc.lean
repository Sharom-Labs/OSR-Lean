module

public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.General
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter04.Section04_05.Lemmas
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.body (rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  have ha : a ≠ 0 := by
    intro hz
    subst a
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem Section04_05_02_01.reductionHolds_of_one_mul_second_integral {cs : List Condition} (F H₁ H₂ K : Expr)
    (h : ReductionHolds FieldInterpretation.real "x" cs F
      (.app2 .add (.app2 .mul K (.var "osrIntegral1")) (.app2 .mul (.int 1) (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)]) :
    ReductionHolds FieldInterpretation.real "x" cs F
      (.app2 .add (.app2 .mul K (.var "osrIntegral1")) (.var "osrIntegral2"))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  intro env guards t source
  obtain ⟨hi,hp⟩ := h env guards t source
  refine ⟨hi, fun Φ hΦ => ?_⟩
  obtain ⟨near,deriv⟩ := hp Φ hΦ
  refine ⟨?_,?_⟩
  · simpa only [Defined, true_and] using near
  · simpa only [eval, Int.cast_one, one_mul] using deriv

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.Holds .real := by
  apply Section04_05_02_01.reductionHolds_of_one_mul_second_integral rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.body (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.result)
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.body (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.result) (.int 1) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion])
  have g2 := guards _ (show rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, FieldInterpretation.real,RealFunctions.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc, _root_.OSR.Toolkit.conditionFNonzeroOrASineEPlusBNonzero] at g1 g2 hw ⊢
  try casesm* _ ∧ _
  have hp := Section04_05.linear_csc_pos_of_eventually_nonneg g1 g2 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)



end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction with
  id := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.gt (.var "m") (.int 1)), (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.conditions[0]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.conditions[1]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.conditions[2]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : 1 < m := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have hmNZ : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.integrals[0]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := Toolkit.hasDerivAt_zpow_succ bin (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at power
    have D := (((co.const_mul ((-(env "b")*(env "d")))).mul power).mul_const ((((env "f")*(env "m")))⁻¹)).add (slope.const_mul (((env "m"))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have st1 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show (m+(-2))+1=(m+(-1)) by omega] at st1
      have st2 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      simp only [st2,st1]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction with
  id := rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.gt (.var "m") (.int 1)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.conditions[0]! ∈ rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.conditions[1]! ∈ rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.conditions[2]! ∈ rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : 1 < m := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have hmNZ : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.integrals[0]! ∈ rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := Toolkit.hasDerivAt_zpow_succ bin (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at power
    have D := (((co.const_mul ((-(env "b")*(env "d")))).mul power).mul_const ((((env "f")*(env "m")))⁻¹)).add (slope.const_mul (((env "m"))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have st1 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show (m+(-2))+1=(m+(-1)) by omega] at st1
      have st2 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      simp only [st2,st1]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction with
  id := rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.gt (.int (-1)) (.var "m")), (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.conditions[0]! ∈ rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.conditions[1]! ∈ rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.conditions[2]! ∈ rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : 2*env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show 2*m+1≠0 by omega)
  have ha : env "a" ≠ 0 := by
    intro h
    have B0 : env "b" = 0 := by rw [h] at bound2; nlinarith [bound2]
    have bn := H.2 (by omega)
    simp [h,B0] at bn
  have hb : env "b" ≠ 0 := by intro h; rw [h] at bound2; exact ha (by nlinarith)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.integrals[0]! ∈ rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := (hasDerivAt_zpow m ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (Or.inl (H.2 (by omega)))).comp t bin
    have D := (((co.const_mul (-((env "b")*(env "c")+-((env "a")*(env "d"))))).mul power).mul_const ((((env "b")*(env "f")*(2*(env "m")+1)))⁻¹)).add (slope.const_mul ((((env "a")^2*(2*(env "m")+1)))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have st2 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => H.2 (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      have st3 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) m (fun h => H.2 (by omega))
      simp only [sub_eq_add_neg] at *
      simp only [st3,st2]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp [expNZ,hf,hb,ha,sn]
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction with
  id := rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.conditions[0]! ∈ rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.conditions[1]! ∈ rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.conditions[2]! ∈ rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have ha := gs _ (show .ne (.var "a") (.int 0) ∈ rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at ha
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.integrals[0]! ∈ rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := Toolkit.hasDerivAt_zpow_succ bin m (fun h => H.2 h)
    have D := (((co.const_mul (((env "b")*((env "b")*(env "c")+-((env "a")*(env "d")))))).mul power).mul_const ((((env "a")*(env "f")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹)).add (slope.const_mul ((((env "a")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹))
    convert D using 1
    · have st3 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) m (fun h => H.2 (by omega))
      simp only [st3]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction: explicit term by the symbolic derivative. -/
theorem rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction_holds_complex_integer_exponents : rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.conditions rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.body rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.result rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  refine two_integral_reduction_holds_on_open DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "x")) ((rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.integrals[0]!).2) ((rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.integrals[1]!).2) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.app2 .mul (.var "b") (.var "d")) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction: explicit term by the symbolic derivative. -/
theorem rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction_holds_complex_integer_exponents : rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.conditions rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.body rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.result rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "x")) (rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.integrals.head!.2) (.app2 .mul (.var "b") (.var "d")) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((1 : ℂ) / (Complex.sin (env "e" + (env "f" * t)))) * hc0; field_simp; ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.var "e")))) (.int 0))]
  priority := 13717
  description := "RUBI 4.5.2.1 #24"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:24" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#24"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents_second_proof : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.Holds .real := by
  refine two_integral_expansion_holds_with_definedness rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.body (rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.integrals[0]!).2 (rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions[1]! ∈ rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g1
  have g3 := hc _ (show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions[3]! ∈ rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g3
  have g4 := hc _ (show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions[4]! ∈ rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv
    tauto
  have hsin : Real.sin (env "e"+env "f"*t) ≠ 0 := by
    have H := hF.self_of_nhds
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at H
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*RealFunctions.csc (env "e") ≠ 0 := by tauto
  have pos := Toolkit.csc_radicand_pos g1 guard hsin nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v)) t := by
      simp only [RealFunctions.csc, one_div]
      fun_prop (disch := assumption)
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, im]
    generalize RealFunctions.csc (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_02_01Rule017LinearInCscOverLinearInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 13716
  description := "RUBI 4.5.2.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:17" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.conditions rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.body rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.result rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.conditions rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.body rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.result rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (env "a" * env "c")).add (hΦ1.const_mul (((env "b" * env "c") + (env "a" * env "d"))))).add (hΦ2.const_mul (env "b" * env "d")))
    convert hD using 1
    · funext v
      simp [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_05_02_01Rule012TwoFactorsOfLinearInCscReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.conditions rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.body rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.result rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "a" * env "c")).add (hΦ1.const_mul (env "b" * env "d")))
    convert hD using 1
    · funext v
      simp [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_05_02_01Rule011TwoFactorsOfLinearInCscReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.conditions rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.body
    rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.result rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.result) = fun w => env "c" * w * (env "a")⁻¹ +
            -((env "b" * env "c" - env "a" * env "d") * (env "a")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize (Real.sin (env "e" + env "f" * t))⁻¹ = K at hD0 ⊢
    generalize hE : env "a" + env "b" * K = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Toolkit

theorem rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.Holds .real := by
  show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerateCopy.Holds .real
  exact rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents_second_proof

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.1 #22: splitting into two integrals. -/
theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.conditions
      rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.body rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.result
      rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  simp only [fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp

theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_real : rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .complex :=
  rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.2.1 #2: `(a + b csc) (c + d csc) = -a c cot²`. -/
theorem rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.conditions
      rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.body rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.result
      rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, M, hM⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨⟨h4, h1⟩, -, h2⟩ := hF
  have h3 : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := h4.mono fun x h => fc.csc_ne _ h
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → (a + b * I.fn .csc (e + f * x)) *
    (c + d * I.fn .csc (e + f * x)) = (-(a * c)) * I.fn .cot (e + f * x) ^ 2 := by
    intro x s0
    have hs := fc.sq (e + f * x)
    rw [fc.cot_eq, fc.csc_eq]
    field_simp
    linear_combination hbd + I.sin (e + f * x) * q1 + a * c * hs
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t h3.self_of_nhds, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.fn .cot (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2, h3] with x h1 h2 h3 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x h3, h0] at h
    simp at h
  refine ⟨⟨⟨h3.mono fun x h => fc.cot_of _ h, hv.mono fun x h => K.int_defined _ _ h⟩, h4, h2.mono
    fun x h => K.defined_of_eq_add_int (-M) h (by push_cast; ring)⟩, fun Φ h =>
    ⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero ha hc)), ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t h3.self_of_nhds)
  simp only [mul_zpow] at e2
  rw [K.pow_eq_pow_mul_zpow (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.fn .csc (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.fn .csc (e + f * t)) n * e2
    | grind

theorem rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_real : rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_complex : rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex :=
  rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.2.1 #15: lowering `m` by 1. -/
theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.body
      rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.result rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, he1, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hg1 hb20 hl1
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hg1 hb20 hl1
    grind

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.5.2.1 #16: lowering `m` by 2. -/
theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.body
      rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.result rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.5.2.1 #20: raising `m` by 1. -/
theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.body
      rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.result rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, he1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hg4 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hg1 hg2 hg3 hg4 hb20 hl1
    grind
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hg1 hg2 hg3 hg4 hb20 hl1
    grind

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.5.2.1 #21: raising `m` by 1. -/
theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.body
      rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.result rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hg1 hb20 hl1
  grind

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H9, hr1⟩, ⟨H9, H9, hr1⟩, H9, H10⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.body)
      rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r :=
      P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * ((-(a * d) / b + d * I.fn .csc
      (e + f * x)) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H10 H8))) (hn1)
  refine ⟨⟨⟨H11, H10⟩, H11, hp1.1⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H11, hp1.1⟩, ⟨H11, H10⟩,
      hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc
      (e + f * x)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (a - b * I.fn .csc
      (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 H8)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : 2 * n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * n - 1 = 2 * n + -1 * 1 by ring]
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + -1 * 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.body)
      rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H10 H8))) (hn1)
  refine ⟨⟨⟨H11, H10⟩, H11, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H11, H12⟩, ⟨H11, H10⟩,
      hn2⟩, H4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc
      (e + f * x))) / (a * I.root (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (a * I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 H8)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.conditions rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.body rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, hp3.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩,
      hn2⟩, H4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ =>
      (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (-(a * d) / b + d * I.fn .csc
      (e + f * x)) n * b * I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := rubi04_05_02_01Rule006ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.conditions rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.body rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)) ^ 2) 2 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 2) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x)) ^ 2) 1 2 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, hp3.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩,
      hn2⟩, pow_ne_zero _ (H4)⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ =>
      (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((4 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 3 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((-1) * 4 * P.pow (-(a * d) / b + d * I.fn .csc
      (e + f * x)) n * a * b * I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc
      (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((4 * P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := rubi04_05_02_01Rule008FiveHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  refine ⟨⟨⟨H9, H8⟩, ⟨H9, H9, H8⟩, H9, H10⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.body rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.result rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H5 hn3 (L.fn.csc_ne _ H8)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H9⟩, (L.root_ne_zero H9 hn5)⟩, ⟨H10, H10⟩, ⟨H10, H9⟩, (L.root_ne_zero H9 hn5)⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 hn5)
  have hs1 := L.root_sq _ H9
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real : rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_02_01Rule017LinearInCscOverLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule017LinearInCscOverLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReduction, rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate) rfl [(.or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.var "e")))) (.int 0)))]
    (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion, rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents

