module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Secant
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
    simp [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)) ?_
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_02_01Rule017LinearInCscOverLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule017LinearInCscOverLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReduction, rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_real_integer_exponents
