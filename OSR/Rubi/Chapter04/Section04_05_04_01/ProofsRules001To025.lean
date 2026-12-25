module

public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
public import OSR.Toolkit.IntegerExponents
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting_holds_real_integer_exponents : rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting.Holds .real := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at h ⊢
  obtain ⟨⟨hs,m,hm,_⟩,_⟩ := h
  have hm2 : intValue? (env "m"+2) = some (m+2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hm]; push_cast; ring)
  refine ⟨⟨⟨m+2,hm2,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hm2] using zpow_ne_zero (m+2) hs
  · simp only [hm2, hm, zpow_add₀ hs]
    norm_num
    field_simp [hs, zpow_ne_zero m hs]
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule := { rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction with
  id := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.conditions[0]! ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.conditions[1]! ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m ≤ -1 := by
    rw [em] at bound1
    by_contra! h
    have hm0 : (0:ℝ) ≤ m := by exact_mod_cast (show (0:ℤ) ≤ m by omega)
    linarith
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : 2*env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show 2*m+1≠0 by omega)
  have ha : env "a" ≠ 0 := by
    intro h
    have B0 : env "b" = 0 := by rw [h] at bound0; nlinarith [bound0]
    have bn := H.2 (by omega)
    simp [h,B0] at bn
  have hb : env "b" ≠ 0 := by intro h; rw [h] at bound0; exact ha (by nlinarith)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.integrals[0]! ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := (hasDerivAt_zpow m ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (Or.inl (H.2 (by omega)))).comp t bin
    have D := (((co.const_mul (-(((env "a")*(env "A"))+-((env "b")*(env "B"))+((env "a")*(env "C"))))).mul power).mul_const ((((env "a")*(env "f")*(2*(env "m")+1)))⁻¹)).add (slope.const_mul ((((env "a")*(env "b")*(2*(env "m")+1)))⁻¹))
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

def rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule := { rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction with
  id := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions[0]! ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions[1]! ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m ≤ -1 := by
    rw [em] at bound1
    by_contra! h
    have hm0 : (0:ℝ) ≤ m := by exact_mod_cast (show (0:ℤ) ≤ m by omega)
    linarith
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : 2*env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show 2*m+1≠0 by omega)
  have ha : env "a" ≠ 0 := by
    intro h
    have B0 : env "b" = 0 := by rw [h] at bound0; nlinarith [bound0]
    have bn := H.2 (by omega)
    simp [h,B0] at bn
  have hb : env "b" ≠ 0 := by intro h; rw [h] at bound0; exact ha (by nlinarith)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals[0]! ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := (hasDerivAt_zpow m ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (Or.inl (H.2 (by omega)))).comp t bin
    have D := (((co.const_mul ((-(env "a")*((env "A")+(env "C"))))).mul power).mul_const ((((env "a")*(env "f")*(2*(env "m")+1)))⁻¹)).add (slope.const_mul ((((env "a")*(env "b")*(2*(env "m")+1)))⁻¹))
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

def rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule := { rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction with
  id := rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "m"))] ++ [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.conditions[0]! ∈ rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.conditions[1]! ∈ rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have ha := gs _ (show .ne (.var "a") (.int 0) ∈ rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at ha
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.integrals[0]! ∈ rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
    norm_num [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := Toolkit.hasDerivAt_zpow_succ bin m (fun h => H.2 h)
    have D := (((co.const_mul (((env "A")*(env "b")^2+-((env "a")*(env "b")*(env "B"))+(env "a")^2*(env "C")))).mul power).mul_const ((((env "a")*(env "f")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹)).add (slope.const_mul ((((env "a")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹))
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

def rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule := { rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction with
  id := rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.gt (.int (-1)) (.var "m"))] ++ [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions[0]! ∈ rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound2 := gs _ (show rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions[2]! ∈ rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have ha := gs _ (show .ne (.var "a") (.int 0) ∈ rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at ha
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound2; exact_mod_cast bound2
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals[0]! ∈ rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
    norm_num [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := Toolkit.hasDerivAt_zpow_succ bin m (fun h => H.2 h)
    have D := (((co.const_mul (((env "A")*(env "b")^2+(env "a")^2*(env "C")))).mul power).mul_const ((((env "a")*(env "f")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹)).add (slope.const_mul ((((env "a")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹))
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

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "m"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "m"))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .gt (.app2 .mul (.int 2) (.var "m")) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13714
  description := "RUBI 4.5.4.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):16" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard2 := hcs (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions[2]!) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard2
  have bound2 : 0 < m := guard2
  have guard3 := hcs (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions[3]!) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard3

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2))))]
  independent := ["b", "e", "f", "A", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ge (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 17807
  description := "RUBI 4.5.4.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):5" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#5"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "m")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + 2) : ℝ) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard1 := hcs (rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1
  have bound1 : m ≤ -1 := by nextBound guard1
  have guard2 := hcs (rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions[2]!) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard2

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^m = (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(m + (-1)) * (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  have power0_3 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(m + (2)) = (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(m + (-1)) * (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (m + (2)) = (m + (-1))+(3:ℕ) by omega)).trans (zpow_add_int (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) (m + (-1)) 3 dom0)
  try simp only [power0_1, power0_3]
  generalize (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(m + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13520
  description := "RUBI 4.5.4.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):1" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#1"

/-- integration.rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "A", "B", "C"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13768
  description := "RUBI 4.5.4.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):10" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#10"

/-- integration.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13712
  description := "RUBI 4.5.4.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):2" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#2"

/-- integration.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1))))
  independent := ["b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13767
  description := "RUBI 4.5.4.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):3" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#3"

/-- integration.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13365
  description := "RUBI 4.5.4.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):7" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#7"

/-- integration.rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "a")) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "B")) (.var "a")) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "A")) (.var "C")))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "a") (.var "C")) (.app2 .mul (.var "B") (.var "b")))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := ["a", "b", "e", "f", "A", "B", "C"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)]
  priority := 13521
  description := "RUBI 4.5.4.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):8" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#8"

/-- integration.rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "a")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "A")) (.var "C"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "C")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := ["a", "b", "e", "f", "A", "C"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)]
  priority := 13713
  description := "RUBI 4.5.4.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):9" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#9"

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

theorem rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (1)).add (hΦ2.const_mul (env "C")))
    convert hD using 1
    · funext v
      simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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

theorem rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (1)).add (hΦ2.const_mul (env "C")))
    convert hD using 1
    · funext v
      simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.conditions rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.result rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
    simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc, hs]
      exact fun h' => (h (by omega)).1
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, hs]
      exact fun h' => (h h').1
  · filter_upwards with w
    simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m +
        1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "A" + env "C" * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.result) =
        fun w => env "B" * (env "b")⁻¹ * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body =
        (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹ + env "C" *
            ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) := by
      simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add hΦ2').congr_deriv ?_
    have e1 : (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hs0 := (hD t hF.self_of_nhds).1
    rw [e1]
    generalize (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 ⊢
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.conditions rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.body
    rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.result rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards with w
    simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "A" * env "b" +
        (env "b" * env "B" - env "a" * env "C") * (Real.sin (env "e" + env "f" * t))⁻¹) *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.result) =
        fun w => env "C" * (env "b")⁻¹ * Φ "I1" w + (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.body =
        (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹ + env "C" *
            ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.conditions rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body
    rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.result rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc, (hD w hw).1] at h ⊢
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
            (Real.sin (env "e" + env "f" * t))⁻¹)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹ + env "C" *
            ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) := by
      simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hA]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
    rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)) (by simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result) = fun w => -(env "b") * env "C" *
            (Real.sin (env "e" + env "f" * w))⁻¹ *
            (Real.cos (env "e" + env "f" * w) / Real.sin (env "e" + env "f" * w)) *
            (2 * env "f")⁻¹ + 2⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hC := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hSi := hS.inv h0
    have hCot := hC.div hS h0
    refine ((((hSi.const_mul _).mul hCot).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize Real.sin (env "e" + env "f" * t) = S at hP h0 ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (2*env "C"*env "b") * hP

theorem rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.conditions rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.body
    rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)) (by simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.result) = fun w => -(env "b") * env "C" *
            (Real.sin (env "e" + env "f" * w))⁻¹ *
            (Real.cos (env "e" + env "f" * w) / Real.sin (env "e" + env "f" * w)) *
            (2 * env "f")⁻¹ + 2⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hC := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hSi := hS.inv h0
    have hCot := hC.div hS h0
    refine ((((hSi.const_mul _).mul hCot).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize Real.sin (env "e" + env "f" * t) = S at hP h0 ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (2*env "C"*env "b") * hP

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.conditions rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body
    rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) *
        (-env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result) = fun w => env "C" * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "A" + env "C" * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) := by
      simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = P
    generalize (Real.sin (env "e" + env "f" * t))⁻¹ = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.conditions rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "C" * env "m") + (env "A" * (env "m" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc1 := hc (.ne (.app2 .mul (.var "f") (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h hn1_0 hn1_1 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.result) =
            fun w => (((env "A" *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ^ (m)) *
            ((env "f" * env "m"))⁻¹) := by
      funext w
      simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body =
        ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (env "A")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t (((env "f" * env "m"))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hr0c : (env "C" * ((m : ℤ) : ℝ)) + (env "A" * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hr0
    have hn1_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ m =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 1) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 2) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"*env "f"*Pm*((m : ℤ) : ℝ) - env "A"*env "b"*env "f"*Pm) *
          hP + (-env "b"*env "f"*Pm) * hr0c

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.4.1 #24: lowering `m` by 2. -/
theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.conditions
      rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.body rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.result
      rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (e + f * t)) (m + (-2)) = P.pow (b * I.cos (e + f * t)) m /
    (b * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.sec_eq] at *
  generalize P.pow (b * I.cos (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.cos (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_real : rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_complex : rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

omit [CharZero 𝕜] in
/-- 4.5.4.1 #25: lowering `m` by 2. -/
theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.conditions
      rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.body rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.result
      rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csc_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (m + (-2)) = P.pow (b * I.sin (e + f * t)) m /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (b * I.sin (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_real : rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_complex : rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4541r17` with the conditions `f ≠ 0` and `m + 1 ≠ 0`. -/
def rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction with
    id := rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .gt (.app2 .mul (.int 2) (.var "m")) (.int 0)] ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.var "m") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.1 #17: lowering `m` by 1. -/
theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
        rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result
      rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion
  _root_.OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.1 #1: raising `m` by 1. -/
theorem rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.conditions
      rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.body
      rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.result rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real : rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_complex : rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.1 #2: raising `m` by 1. -/
theorem rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.conditions
      rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body
      rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real : rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_complex : rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.1 #3: closed form. -/
theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.conditions
      rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body
      rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_complex : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.1 #5: raising `m` by 2. -/
theorem rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.body
      rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb20]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : C * m + A * (m + 1) = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hg1 hg2 hb20
  grind

theorem rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.1 #6: rewriting as another integral. -/
theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : C * m + A * (m + 1) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hb20
  grind

theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body
    rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.integrals
  intro env hc t hF
  have hn2_0 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction])
  have hn2_1 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn2_0 hn2_1 ⊢
    tauto
  · simp only [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "b" *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.result) =
            fun w => (((((-1) * env "C") *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) +
            (((env "C" * env "m") + (env "A" * (env "m" + 1))) * ((env "m" + 1))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body =
        ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        env "C"))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C") * hP
    · have hdm : (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ m =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 1) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 2) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "b"*env "f"*P*((m : ℤ) : ℝ) + env "C"*env "b"*env "f"*P) * hP

omit [CharZero 𝕜] in
/-- 4.5.4.1 #7: splitting into two integrals. -/
theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.conditions
      rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body
      rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.result rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_complex : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.1 #12: raising `m` by 1. -/
theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
      rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬2 * m + 1 = 0 := ord2.2.2.1 _ hcs.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, -, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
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
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_exponents_ne_zero_of_order

/-- 4.5.4.1 #13: raising `m` by 1. -/
theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
      rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬2 * m + 1 = 0 := ord2.2.2.1 _ hcs.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, -, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_exponents_ne_zero_of_order

/-- 4.5.4.1 #14: rewriting as another integral. -/
theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.conditions
      rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.body
      rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hk1, hn3, hn1, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.1 #14 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.conditions rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.body rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.conditions ++ []) rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.body rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.result
      rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0]

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex_integer_exponents : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .complex :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex

end

/-- 4.5.4.1 #15: rewriting as another integral. -/
theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * C * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.1 #15 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions ++ []) rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result
      rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0]

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex_integer_exponents : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .complex :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex

end

/-- 4.5.4.1 #16: lowering `m` by 1. -/
theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
      rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.4.1 #20: raising `m` by 1. -/
theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
      rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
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
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.5.4.1 #21: raising `m` by 1. -/
theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
      rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hl1, hn2, hn3⟩ := hcs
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
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.conditions rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.body rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.result rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "B" = B, env "C" = C at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H11, H9⟩, H11⟩, H11, H11, hp1.1⟩, ⟨H3, H3⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  field_simp
  ring

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_real : rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.HoldsForAllExponents .real := rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_complex : rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.HoldsForAllExponents .complex := rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.conditions rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.body rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.result rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "C" = C at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H9, H8⟩, H9⟩, H9, H9, hp1.1⟩, ⟨H3, H3⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  field_simp
  ring

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_real : rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.HoldsForAllExponents .real := rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_complex : rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.HoldsForAllExponents .complex := rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.conditions rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.body rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.result rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨H5, H6, H7⟩ := hF
  refine ⟨⟨H6, H6, H6, H7⟩, ⟨H4, H4⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_real : rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_complex : rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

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

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.body (rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.integrals[0]!).2 (rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.conditions[0]! ∈ rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.conditions by simp [rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion])
  normalise [rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  solve_linear



end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting_holds_complex : rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting, rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting_holds_real : rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting, rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting_holds_real_integer_exponents : rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting, rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion, rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .add (.var "m") (.int 1)) (.int 0))]
    (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .add (.var "m") (.int 1)) (.int 0))]
    (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_complex : rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_real : rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_real_integer_exponents : rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm_holds_complex : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm, rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm_holds_real : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm, rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm_holds_real_integer_exponents : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm, rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ge (.int (-1)) (.var "m")) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ge (.int (-1)) (.var "m")) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      have h1 := h (.ge (.int (-1)) (.var "m")) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion_holds_complex : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion, rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion_holds_real : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion, rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion, rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents

