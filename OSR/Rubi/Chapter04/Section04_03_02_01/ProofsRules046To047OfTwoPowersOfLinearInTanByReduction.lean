module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula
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

def rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction with id := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.var "m") (.int 2)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have ixm1 : intValue? (env "m"+(-3:ℝ))=some (m+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixm2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixm3 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixn5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[0]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[1]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[2]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g2
  have g3 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[3]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g3
  have boundm : 2 < m := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[4]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g4
  have boundn : n < -1 := by rw [en] at g4;exact_mod_cast g4
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hd
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hz : env "n"+1 ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.integrals[0]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate])
    norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := Toolkit.hasDerivAt_zpow_succ binm (m+(-3)) (fun h => by dsimp; grind)
    rw [show (m+(-3))+1=(m+(-2)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := Toolkit.hasDerivAt_zpow_succ binn n (fun h => by dsimp; grind)
    rw [show n+1=(n+(1)) by omega] at pown
    have D := (((powm.const_mul (((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))^2))).mul pown).mul_const (((env "d")*(env "f")*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "d")*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹))).neg)
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm1 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-3)) (fun h => by grind)
      rw [show (m+(-3))+1=(m+(-2)) by omega] at stm1
      have stm2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stm2
      have stm3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at stm3
      simp only [stm3,stm2,stm1]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^(m+(-3)) = Vm
      have stn4 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) n (fun h => by grind)
      simp only [stn4]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^n = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_only_if_d_ne_zero (extra : List Condition)
    (valid : ReductionHolds .real "x" (rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions ++ extra) rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.body rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.result rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.exists_result_defined_of_one_integral_reduction_real rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.body rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.result rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.integrals[0]!.2 _ valid env gs t hs
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at H
  tauto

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
/-- 4.3.2.1 #46: lowering `m` by 3 and raising `n` by 1. -/
theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, hl1, -, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2k := hb2.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2n.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, Toolkit.pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20 hb40 hl1
  grind

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int
      (-1))) (.int 0)]}

theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Ho1, -, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 3) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * n + (k1 : 𝕜) - 2 ≠ 0 := fun h => H8 (by linear_combination (1 / 2) * h)
  have hn2 : d * f * ((k1 : 𝕜) / 2 + n + -1 * 1) ≠ 0 := by
    rw [show d * f * ((k1 : 𝕜) / 2 + n + -1 * 1) = (1 / 2) * d * f * (2 * n + (k1 : 𝕜) - 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H5)) (hn1)
  have hn3 : d * ((k1 : 𝕜) / 2 + n + -1 * 1) ≠ 0 := by
    rw [show d * ((k1 : 𝕜) / 2 + n + -1 * 1) = (1 / 2) * d * (2 * n + (k1 : 𝕜) - 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)
  refine ⟨⟨⟨⟨H11, hp5.1⟩, H11, H12⟩, H11, H11⟩, ⟨⟨⟨⟨⟨H11, hp1.1⟩, H11, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : (k1 : 𝕜) / 2 + n + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + n + -1 * 1 = (1 / 2) * (2 * n + (k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents
