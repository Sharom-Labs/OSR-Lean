module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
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

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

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

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents
