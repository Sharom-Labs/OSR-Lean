module

public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Secant
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.body (rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 hw ⊢
  generalize Real.sin (env "c" + env "d" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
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
open OSR OSR.Calculus

def rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_01Rule010PowerOfLinearInCscReduction with
  id := rubi04_05_01_01Rule010PowerOfLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 1<n := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_05_01_01Rule010PowerOfLinearInCscReduction.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase pair.1
    have u := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(-2)) (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b")^2)).mul powU).mul_const (((env "d")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")*((env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      by_cases boundary : n=2
      · subst n
        norm_num at en
        norm_num [en,Int.reduceNeg,RealFunctions.csc,Real.cot_eq_cos_div_sin] 
        have sn := pair.1
        have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
        field_simp
        ring_nf at *
      push_cast
      have step2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-3)) (fun h => False.elim (by omega))
      rw [show (n+(-3))+1=(n+(-2)) by omega] at step2
      have step3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at step3
      have step4 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      rw [show (n+(-2))-1=(n+(-3)) by omega]
      simp only [step4,step3,step2]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_01Rule012PowerOfLinearInCscReduction with
  id := rubi04_05_01_01Rule012PowerOfLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ge (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule012PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction,rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction,rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction,rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n ≤ -1 := by
    rw [en] at bound1
    exact_mod_cast (show (n:ℝ) ≤ -1 by rcases bound1 with h | h <;> linarith)
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_05_01_01Rule012PowerOfLinearInCscReduction.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule012PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : 2*env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show 2*n+1≠0 by omega)
  have ha : env "a" ≠ 0 := by
    intro h
    have hb : env "b" = 0 := by nlinarith [bound0]
    have hU := pair.2 (by omega)
    simp [h,hb] at hU
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_01Rule012PowerOfLinearInCscReduction,rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule012PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule012PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_01Rule012PowerOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction,rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule012PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase pair.1
    have u := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow n (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (Or.inl (pair.2 (by omega)))).comp t u
    have explicit := (((co.const_mul ((-1:ℝ))).mul powU).mul_const (((env "d")*(2*(env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "a")^2*(2*(env "n")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have step4 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => pair.2 (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      have step5 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) n (fun h => pair.2 (by omega))
      simp only [step5,step4]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_01Rule017PowerOfLinearInCscReduction with
  id := rubi04_05_01_01Rule017PowerOfLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 2)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 2<n := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_05_01_01Rule017PowerOfLinearInCscReduction.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase pair.1
    have u := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(-2)) (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b")^2)).mul powU).mul_const (((env "d")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have step2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-3)) (fun h => False.elim (by omega))
      rw [show (n+(-3))+1=(n+(-2)) by omega] at step2
      have step3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at step3
      have step4 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      rw [show (n+(-2))-1=(n+(-3)) by omega]
      simp only [step4,step3,step2]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_01Rule020PowerOfLinearInCscReduction with
  id := rubi04_05_01_01Rule020PowerOfLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.ne (.var "a") (.int 0)) ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n< -1 := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_05_01_01Rule020PowerOfLinearInCscReduction.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase pair.1
    have u := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(1)) (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (Or.inl (pair.2 (by omega)))).comp t u
    have explicit := (((co.const_mul ((env "b")^2)).mul powU).mul_const (((env "a")*(env "d")*((env "n")+1)*((env "a")^2+ -(env "b")^2))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "a")*((env "n")+1)*((env "a")^2+ -(env "b")^2))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have step5 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) n (fun h => pair.2 (by omega))
      rw [show (n+(1))-1=n by omega]
      simp only [step5]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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

/-- integration.rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13529
  description := "RUBI 4.5.1.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:17" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#17"

/-- integration.rubi04_05_01_01Rule004CscClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_01Rule004CscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_01Rule004CscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4"
  shape := .antideriv; x := "x"
  body := (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arctanh (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13373
  description := "RUBI 4.5.1.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#4"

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

theorem rubi04_05_01_01Rule008SquareOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule008SquareOfLinearInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_01Rule008SquareOfLinearInCscReduction.conditions rubi04_05_01_01Rule008SquareOfLinearInCscReduction.body rubi04_05_01_01Rule008SquareOfLinearInCscReduction.result rubi04_05_01_01Rule008SquareOfLinearInCscReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul ((env "a" ^ 2))).add (hΦ1.const_mul ((2 : ℝ) * env "a" * env "b"))).add (hΦ2.const_mul ((env "b" ^ 2))))
    convert hD using 1
    · funext v
      simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_05_01_01.neg_one_lt_cos_and_lt_one_of_sin_ne_zero {u : ℝ} (h : Real.sin u ≠ 0) :
    -1 < Real.cos u ∧ Real.cos u < 1 := by
  have hs : 0 < Real.sin u ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
  have hc : Real.cos u ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq u]
  exact abs_lt.mp (sq_lt_one_iff_abs_lt_one _ |>.mp hc)

theorem rubi04_05_01_01Rule004CscClosedFormNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule004CscClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_05_01_01Rule004CscClosedFormNondegenerate.conditions rubi04_05_01_01Rule004CscClosedFormNondegenerate.body
    rubi04_05_01_01Rule004CscClosedFormNondegenerate.result
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_01Rule004CscClosedFormNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_05_01_01Rule004CscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real] using h
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := Section04_05_01_01.neg_one_lt_cos_and_lt_one_of_sin_ne_zero (hD w hw)
    simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd, h.1, h.2]
  · have hs := hD t hF.self_of_nhds
    have hcm := Section04_05_01_01.neg_one_lt_cos_and_lt_one_of_sin_ne_zero hs
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_01Rule004CscClosedFormNondegenerate.result) =
        fun w => -Real.artanh (Real.cos (env "c" + env "d" * w)) * (env "d")⁻¹ := by
      funext w; simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun]
    have h := (((Toolkit.hasDerivAt_artanh_of_mem hcm.1 hcm.2).comp t
      ((Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t))).neg.mul_const
      (env "d")⁻¹)
    refine h.congr_deriv ?_
    have h1 : 1 - Real.cos (env "c" + env "d" * t) ^ 2 = Real.sin (env "c" + env "d" * t) ^ 2 := by
      rw [Real.cos_sq']; ring
    rw [h1]
    simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate, eval, FieldInterpretation.real, RealFunctions.csc]
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.conditions rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.body
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
        1 + env "a" * (env "b")⁻¹ * Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h
    obtain ⟨hsw, hne⟩ := h
    refine ⟨hsw, ?_⟩
    intro h0
    apply hne
    field_simp
    field_simp at h0
    linear_combination h0
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb] using (hD w hw).2
  · filter_upwards with w
    simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, ha]
  · simp only [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((1 + env "a" * (env "b")⁻¹ * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.result) =
        fun w => w * (env "a")⁻¹ + -(env "a")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "c" + env "d" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine (((hasDerivAt_id t).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "c" + env "d" * t) = S at hs0 hq0 ⊢
    have hq1 : env "b" + env "a" * S ≠ 0 := by
      intro h0; apply hq0; field_simp; linear_combination h0
    rw [show 1 + env "a" * (env "b")⁻¹ * S = (env "b" + env "a" * S) / env "b" by
      field_simp]
    rw [show env "a" + env "b" * S⁻¹ = (env "b" + env "a" * S) / S by field_simp; ring]
    generalize hE : env "b" + env "a" * S = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus

/-- `rubi4511r3` with the condition `d ≠ 0`. -/
def rubi04_05_01_01Rule003CscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_01Rule003CscPowerReduction with
    id := rubi04_05_01_01Rule003CscPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.1 #3: raising `n` by 2. -/
theorem rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule003CscPowerReductionNondegenerate.conditions
      rubi04_05_01_01Rule003CscPowerReductionNondegenerate.body
        rubi04_05_01_01Rule003CscPowerReductionNondegenerate.result
      rubi04_05_01_01Rule003CscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule003CscPowerReductionNondegenerate, rubi04_05_01_01Rule003CscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hi1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.csc (c + d * t)) n
    * (b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.csc (c + d * t)) n
    * (b * I.fn UnaryOperation.csc (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  field_simp
  grind

theorem rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_real : rubi04_05_01_01Rule003CscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_complex : rubi04_05_01_01Rule003CscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.1 #20: rewriting as the same integral. -/
theorem rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.conditions
      rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.body rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.result
      rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_real : rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex :=
  rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_05_01_01.real_powDefined_inv {u p : ℝ} (h : PowerExtension.real.powDefined u p) :
  PowerExtension.real.powDefined u⁻¹ p :=
  h.elim (fun h => Or.inl (inv_pos.2 h)) fun ⟨h, hk⟩ => Or.inr ⟨inv_ne_zero h, hk⟩

/-- 4.5.1.1 #6: the prefactor is locally constant. -/
theorem rubi04_05_01_01Rule007CscPowerRewriting_holds_real : rubi04_05_01_01Rule007CscPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_05_01_01Rule007CscPowerRewriting.conditions
    rubi04_05_01_01Rule007CscPowerRewriting.body rubi04_05_01_01Rule007CscPowerRewriting.result
      rubi04_05_01_01Rule007CscPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_05_01_01Rule007CscPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2⟩ := hF
  simp only [fc.csc_eq] at *
  have b0 : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h2.self_of_nhds)
  have h3 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b⁻¹ * FieldInterpretation.real.sin (c + d * x)) n :=
    h2.mono fun x h => by
      have h := Section04_05_01_01.real_powDefined_inv h
      rwa [mul_inv, inv_inv] at h
  simp only [mul_comm (FieldInterpretation.real.sin _) b⁻¹]
  have h4 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b⁻¹ * FieldInterpretation.real.sin (c + d * x)) (n + -1) :=
    h3.mono fun x h => K.defined_add_neg_one h
  have h5 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * (FieldInterpretation.real.sin (c + d * x))⁻¹) (n + -1) :=
    h2.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨Or.inl b0, h3⟩, h3.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩,
    fun Φ h => ⟨⟨⟨h1, h5⟩, Or.inl b0, h4⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (c + d * v))
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul d).const_add c))
    h4.self_of_nhds h5.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (b⁻¹ * _) (n + -1))] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ h3.self_of_nhds
  have n2 := K.ne_zero _ _ h2.self_of_nhds
  have n3 := K.ne_zero _ _ h3.self_of_nhds
  have s0 : FieldInterpretation.real.sin (c + d * t) ≠ 0 := right_ne_zero_of_mul n3
  rw [K.pow_add_neg_one _ n2, K.pow_add_neg_one _ n3]
  generalize PowerExtension.real.pow (b⁻¹ * FieldInterpretation.real.sin (c + d * t)) n = W at n1 ⊢
  generalize PowerExtension.real.pow (b * (FieldInterpretation.real.sin (c + d * t))⁻¹) n = V
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4511r2` with the condition `d ≠ 0`. -/
def rubi04_05_01_01Rule002CscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_01Rule002CscPowerReduction with
    id := rubi04_05_01_01Rule002CscPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.1 #2: lowering `n` by 2. -/
theorem rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule002CscPowerReductionNondegenerate.conditions
      rubi04_05_01_01Rule002CscPowerReductionNondegenerate.body
        rubi04_05_01_01Rule002CscPowerReductionNondegenerate.result
      rubi04_05_01_01Rule002CscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule002CscPowerReductionNondegenerate, rubi04_05_01_01Rule002CscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hi1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.csc (c + d * t))
    n / (b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.csc (c + d * t))
    n / (b * I.fn UnaryOperation.csc (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_real : rubi04_05_01_01Rule002CscPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_complex : rubi04_05_01_01Rule002CscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule012PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.1 #10: lowering `n` by 2. -/
theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hl1, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (c + d * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hb20 hl1
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hb20 hl1
    grind

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.5.1.1 #12: raising `n` by 1. -/
theorem rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬2 * n + 1 = 0 := ord2.1 _ hcs.2.1
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬2 * n + 1 = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (c + d * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.complex_linear_exponents_ne_zero_of_order

/-- 4.5.1.1 #17: lowering `n` by 3. -/
theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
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
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have hx : ¬n + -1 = 0 := (ord2.2.1 _ hcs.2.1).1
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2k := hb2.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (c + d * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, Toolkit.pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_exponents_ne_zero_of_order

/-- 4.5.1.1 #20: raising `n` by 1. -/
theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (c + d * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_01_01Rule001CscPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_01_01Rule001CscPowerSubstitution.x rubi04_05_01_01Rule001CscPowerSubstitution.conditions rubi04_05_01_01Rule001CscPowerSubstitution.body rubi04_05_01_01Rule001CscPowerSubstitution.result
      rubi04_05_01_01Rule001CscPowerSubstitution.integrals rubi04_05_01_01Rule001CscPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hsin, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .cot) u) ((I.fn .cot) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .cot) u) "x" = (I.fn .cot) u :=
      (Function.update_self ..).trans (one_mul _)
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcsc : evalWithPowers I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .csc) hφ).trans (by
          rw [A.csc_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.monomial_pow_div_factor (m := "n") K vcsc hn (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.add (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)) (.mul
      (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_05_01_01Rule001CscPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_01Rule001CscPowerSubstitution .real :=
  rubi04_05_01_01Rule001CscPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_01Rule001CscPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_01Rule001CscPowerSubstitution .complex :=
  rubi04_05_01_01Rule001CscPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion.conditions rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion.body rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion.result rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (c + d * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (c + d * x)) 2 * (a + b * I.fn .csc (c + d * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H5, ⟨H5, hr1⟩, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ⟨H5, H5⟩, ⟨H5, hr1⟩,
      (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (c + d * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hs1 := L.root_sq _ hr1
  generalize I.fn .csc (c + d * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion_holds_real : rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion_holds_complex : rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_01_01Rule016ThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.conditions rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.body
        rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.result rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hn1 : 1 + a * b⁻¹ * I.sin (c + d * x) ≠ 0 := by
    rw [show 1 + a * b⁻¹ * I.sin (c + d * x) = ((a * I.sin (c + d * x) + b)) / (b) by
        (generalize I.sin (c + d * x) = X2 at *; field_simp <;> ring)]
    exact div_ne_zero ((fun h => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := c + d * x)
        (L.fn.csc_ne _ H5) H6) (by linear_combination h))) (H3)
  refine ⟨⟨H3, hn1⟩, ⟨H2, H2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b * I.fn .csc (c + d * x)) / ((a + b * I.fn .csc (c + d * x)) *
      (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hn2 : a * I.sin (c + d * x) + b ≠ 0 := fun h => (fun h => (L.fn.add_mul_sin_ne_zero_of_csc (a := a)
      (b := b) (u := c + d * x) (L.fn.csc_ne _ H5) H6) (by linear_combination h))
    (show a * I.sin (c + d * x) + b = 0 by linear_combination h)
  generalize I.fn .csc (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize eD1 : 1 + a * b⁻¹ * X2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : a * X2 + b = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_real : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_complex : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_01_01Rule006CscPowerRewritingNondegenerate : CalculusRule := { rubi04_05_01_01Rule006CscPowerRewriting with
  id := rubi04_05_01_01Rule006CscPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.var "b") (.int 0))] }

theorem rubi04_05_01_01Rule006CscPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.conditions rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.body
        rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.result rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_01Rule006CscPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_01Rule006CscPowerRewritingNondegenerate, rubi04_05_01_01Rule006CscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have Ho1 := hc
  obtain ⟨H1, H2⟩ := hF
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (c + d * x) * h)
  have hc1 : PowerHasValue P (b) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (I.sin (c + d * x)) n ((P.pow (b * I.fn .csc
      (c + d * x)) n)⁻¹ * P.pow b n) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hc1).congr
      (by have hz0 : b ≠ 0 := hn1; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := I.sin (c + d * x)) (e := n) (r := (P.pow (b * I.fn .csc
      (c + d * x)) n)⁻¹ * P.pow b n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * I.fn .csc (c + d * x)) (e := n + -1) (r := P.pow (b * I.fn .csc
      (c + d * x)) n * (b * I.fn .csc (c + d * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.sin (c + d * x)) (e := n + -1) (r := (P.pow (b * I.fn .csc
      (c + d * x)) n)⁻¹ * P.pow b n * (I.sin (c + d * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩,
      hp1.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow b n * d * n * ψ)) (L.fn.cot_csc (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow b n * I.cos (c + d * x) * I.fn .csc
      (c + d * x) * d * n * ψ)) / I.sin (c + d * x)) (L.fn.sin_csc (c + d * x)) ?_
  have hsd1 := S.scale (b) (b * I.fn .csc (c + d * x)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx1 : P.pow (b * I.fn .csc (c + d * x)) n ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow b n ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hx4 : I.sin (c + d * x) ≠ 0 := (L.fn.csc_ne _ H1)
  generalize I.fn .csc (c + d * x) = X1 at *
  generalize P.pow (b * X1) n = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize P.pow b n = X4 at *
  generalize I.fn .cot (c + d * x) = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize X4 = X7 at *
  field_simp
  ring

theorem rubi04_05_01_01Rule006CscPowerRewritingNondegenerate_holds_real : rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_05_01_01Rule006CscPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real .real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule010PowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule010PowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule010PowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_01Rule012PowerOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule012PowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction, rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_01Rule012PowerOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule012PowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction, rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_01Rule012PowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule012PowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction, rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule017PowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule017PowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule017PowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule020PowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule020PowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule020PowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy, rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate]) (by simp)
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_01Rule002CscPowerReduction_holds_complex : rubi04_05_01_01Rule002CscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_01Rule002CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule002CscPowerReduction, rubi04_05_01_01Rule002CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_01Rule002CscPowerReduction_holds_real : rubi04_05_01_01Rule002CscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_01Rule002CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule002CscPowerReduction, rubi04_05_01_01Rule002CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_01Rule003CscPowerReduction_holds_complex : rubi04_05_01_01Rule003CscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_01Rule003CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule003CscPowerReduction, rubi04_05_01_01Rule003CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_01Rule003CscPowerReduction_holds_real : rubi04_05_01_01Rule003CscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_01Rule003CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule003CscPowerReduction, rubi04_05_01_01Rule003CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_01Rule004CscClosedForm_holds_real_integer_exponents : rubi04_05_01_01Rule004CscClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule004CscClosedFormNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule004CscClosedForm, rubi04_05_01_01Rule004CscClosedFormNondegenerate]) (by simp)
    rubi04_05_01_01Rule004CscClosedFormNondegenerate_holds_real_integer_exponents

section

set_option linter.unusedSimpArgs false

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.5.1.1 #4, off the branch cuts of arctanh(cos(c + d x)) -/
def rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4"
  shape := .antideriv; x := "x"
  body := (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arctanh (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 13373
  description := "RUBI 4.5.1.1 #4, off the branch cuts of arctanh(cos(c + d x))"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#4"

/-- The heads `rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.conditions rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.body rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts] at hc
  have hv := hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "c") (show env "d" ≠ 0 from hc)
  simp only [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts], (hv.const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts]⟩
  · exact ⟨.of_forall fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts], ((hv.const_mul (show (-1 : ℂ) ≠ 0 by norm_num)).const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts]⟩

/-- Instance: `c = π/2` and `d = 1`, near `x = 0`. -/
theorem rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.heads rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.body rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.offCutComplex) rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d at *
  have L := InterpretationLaws.complexWithHeads E
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  have s0 : (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ≠ 0 := L.fn.csc_ne _ hF.self_of_nhds
  have hA : ∀ z : ℂ, 1 + z ∈ Complex.slitPlane → 1 + -z ∈ Complex.slitPlane → (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh z :=
    fun z h1 h2 => ⟨h1, by rwa [sub_eq_add_neg]⟩
  have hl : HasDerivAt (fun v : ℂ => c + d * v) d t := (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  have D := ((HasDerivAt.comp t (h := fun v => (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * v))
    (ic.hasDerivAt_arctanh _ (hA _ hC.1.self_of_nhds hC.2.self_of_nhds)) ((L.fn.cos (c + d * t)).comp t hl)).mul_const d⁻¹).neg
  refine ⟨⟨(hC.1.and hC.2).mono fun v hv => hA _ hv.1 hv.2, .inl hcs⟩, D.congr_deriv ?_⟩
  have q := L.fn.sq (c + d * t)
  have e : 1 + -(FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * t) ^ 2 = (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ^ 2 := by linear_combination -q
  rw [e, L.fn.csc_eq]
  field_simp

end OSR.Rubi

end
