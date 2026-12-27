module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction with id := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.var "m") (.int 1)), (.gt (.var "n") (.int 0)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have ixm2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixm3 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixn3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[0]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[1]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[2]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g2
  have g3 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[3]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g3
  have boundm : 1 < m := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[4]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g4
  have boundn : 0 < n := by rw [en] at g4;exact_mod_cast g4
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hz : env "m"+env "n"+(-1) ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.integrals[0]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate])
    norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := Toolkit.hasDerivAt_zpow_succ binm (m+(-2)) (fun h => by dsimp; grind)
    rw [show (m+(-2))+1=(m+(-1)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := Toolkit.hasDerivAt_zpow_succ binn (n+(-1)) (fun h => by dsimp; grind)
    rw [show (n+(-1))+1=n by omega] at pown
    have D := (((powm.const_mul ((env "b"))).mul pown).mul_const (((env "f")*((env "m")+(env "n")+((-1:ℝ)*(1:ℝ))))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "m")+(env "n")+((-1:ℝ)*(1:ℝ)))⁻¹))))
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stm2
      have stm3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at stm3
      simp only [stm3,stm2]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^(m+(-2)) = Vm
      have stn3 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at stn3
      simp only [stn3]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^(n+(-1)) = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.body rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.result rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "c") + ((-1 : ℝ) * env "b" * env "d")) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul ((env "b" ^ 2) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℝ) * (env "d" ^ 2) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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

theorem rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.body rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.result rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "c") + ((-1 : ℂ) * env "b" * env "d")) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul ((env "b" ^ 2) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℂ) * (env "d" ^ 2) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals ring1
    · simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.2.1 #51: lowering `m` by 2 and `n` by 1. -/
theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬m + n + -1 = 0 := ord2.2.2.2 _ _ hcs.2.2.2.1 hcs.2.2.2.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, -, -, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : m + n + -1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40 hl1
  grind

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_linear_exponents_ne_zero_of_order

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents
