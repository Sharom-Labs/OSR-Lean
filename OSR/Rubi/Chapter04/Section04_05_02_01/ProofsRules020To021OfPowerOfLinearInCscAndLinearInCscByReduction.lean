module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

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

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents
