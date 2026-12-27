module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules005To031
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate : CalculusRule := { rubi04_05_07Rule023TanPowerTimesSecPowerReduction with id := rubi04_05_07Rule023TanPowerTimesSecPowerReduction.id ++ "Nondegenerate",conditions := [(.gt (.var "m") (.int 1)), (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "n")) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.app2 .mul (.int 2) (.var "p")) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have H := source.self_of_nhds
    simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp] at H
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have i1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have i2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have g0 := gs _ (show rubi04_05_07Rule023TanPowerTimesSecPowerReduction.conditions[0]! ∈ rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate])
  have g1 := gs _ (show rubi04_05_07Rule023TanPowerTimesSecPowerReduction.conditions[1]! ∈ rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate])
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 g1 hf
  have bound : 1 < m := by rw [em] at g0;exact_mod_cast g0
  have H := source.self_of_nhds
  norm_num [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2] at H
  have hc : Real.cos (env "e"+env "f"*t)≠0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2] at h ⊢
    grind
  · have slope := slopes _ (show rubi04_05_07Rule023TanPowerTimesSecPowerReduction.integrals[0]! ∈ rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.integrals by simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate])
    norm_num [rubi04_05_07Rule023TanPowerTimesSecPowerReduction,rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have SD := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "c") hc
    have np := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative SD n (fun v => by dsimp;exact mul_ne_zero (by tauto) (by tauto))
    have scaled := np.const_mul (env "b")
    have ww := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative (L:=(n:ℝ)*(env "f"*Real.tan (env "e"+env "f"*t))) (scaled.congr_deriv (by ring)) p (fun v => by dsimp;exact mul_ne_zero (by tauto) (by tauto))
    have yt := tanD.const_mul (env "d")
    have yp := Toolkit.hasDerivAt_zpow_succ yt (m+(-2)) (fun h => by dsimp;grind)
    rw [show (m+(-2))+1=m+(-1) by omega] at yp
    have D := (((yp.const_mul (env "d")).mul ww).mul_const (env "f"*(env "p"*env "n"+env "m"+(-1)))⁻¹).add ((slope.const_mul ((env "d")^2*(env "m"+(-1))*(env "p"*env "n"+env "m"+(-1))⁻¹)).neg)
    convert D using 1
    all_goals
      have st1 := Toolkit.zpow_succ_eq_mul (env "d"*Real.tan (env "e"+env "f"*t)) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at st1
      have st2 := Toolkit.zpow_succ_eq_mul (env "d"*Real.tan (env "e"+env "f"*t)) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at st2
      simp only [st2,st1]
      generalize (env "d"*Real.tan (env "e"+env "f"*t))^(m+(-2)) = V
      generalize ((env "b"*(env "c"*RealFunctions.sec (env "e"+env "f"*t))^n)^p) = W
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en,←ep]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate : CalculusRule := { rubi04_05_07Rule024TanPowerTimesSecPowerReduction with id := rubi04_05_07Rule024TanPowerTimesSecPowerReduction.id ++ "Nondegenerate",conditions := [(.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "n")) (.var "m")) (.int 1)) (.int 0)), (.int (.app2 .mul (.app2 .mul (.int 2) (.var "p")) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have H := source.self_of_nhds
    simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp] at H
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have i1 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have i2 : intValue? (env "m"+(2:ℝ))=some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have g0 := gs _ (show rubi04_05_07Rule024TanPowerTimesSecPowerReduction.conditions[0]! ∈ rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate])
  have g1 := gs _ (show rubi04_05_07Rule024TanPowerTimesSecPowerReduction.conditions[1]! ∈ rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate])
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 g1 hf
  have bound : m < -1 := by rw [em] at g0;exact_mod_cast g0
  have H := source.self_of_nhds
  norm_num [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2] at H
  have hc : Real.cos (env "e"+env "f"*t)≠0 := by tauto
  have hd : env "d"≠0 := by grind
  have hz : env "m"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2] at h ⊢
    grind
  · have slope := slopes _ (show rubi04_05_07Rule024TanPowerTimesSecPowerReduction.integrals[0]! ∈ rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.integrals by simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate])
    norm_num [rubi04_05_07Rule024TanPowerTimesSecPowerReduction,rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,i1,i2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have SD := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "c") hc
    have np := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative SD n (fun v => by dsimp;exact mul_ne_zero (by tauto) (by tauto))
    have scaled := np.const_mul (env "b")
    have ww := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative (L:=(n:ℝ)*(env "f"*Real.tan (env "e"+env "f"*t))) (scaled.congr_deriv (by ring)) p (fun v => by dsimp;exact mul_ne_zero (by tauto) (by tauto))
    have yt := tanD.const_mul (env "d")
    have yp := Toolkit.hasDerivAt_zpow_succ yt m (fun h => by dsimp;grind)
    have D := ((yp.mul ww).mul_const (env "d"*env "f"*(env "m"+1))⁻¹).add ((slope.const_mul ((env "p"*env "n"+env "m"+1)*((env "d")^2*(env "m"+1))⁻¹)).neg)
    convert D using 1
    all_goals
      have st3 := Toolkit.zpow_succ_eq_mul (env "d"*Real.tan (env "e"+env "f"*t)) m (fun h => by grind)
      rw [show m+1=(m+(1)) by omega] at st3
      have st4 := Toolkit.zpow_succ_eq_mul (env "d"*Real.tan (env "e"+env "f"*t)) (m+(1)) (fun h => by grind)
      rw [show (m+(1))+1=(m+(2)) by omega] at st4
      simp only [st4,st3]
      generalize (env "d"*Real.tan (env "e"+env "f"*t))^m = V
      generalize ((env "b"*(env "c"*RealFunctions.sec (env "e"+env "f"*t))^n)^p) = W
      rw [←em,←en,←ep]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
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

/-- integration.rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 13370
  description := "RUBI 4.5.7 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:6" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#6"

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

theorem rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.conditions rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.body
    rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.result rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
        env "b" + env "a" * Real.cos (env "e" + env "f" * w) ^ 2 ≠ 0 := by
    intro w h
    simp [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.sec] at h
    obtain ⟨hcw, hne⟩ := h
    refine ⟨hcw, ?_⟩
    intro h0
    apply hne
    have hC2 : Real.cos (env "e" + env "f" * w) ^ 2 ≠ 0 := pow_ne_zero 2 hcw
    field_simp
    linear_combination h0
  obtain ⟨hc0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] using (hD w hw).2
  · filter_upwards with w
    simp [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, ha]
  · simp only [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + env "a" * Real.cos (env "e" + env "f" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.result) =
        fun w => w * (env "a")⁻¹ + -(env "b" * (env "a")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate.body =
        (env "a" + env "b" * ((Real.cos (env "e" + env "f" * t))⁻¹) ^ 2)⁻¹ := by
      simp [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.sec]
    rw [hfun, hEF]
    refine (((hasDerivAt_id t).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Real.cos (env "e" + env "f" * t) = C at hc0 hq0 ⊢
    have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hc0
    rw [show env "a" + env "b" * (C⁻¹) ^ 2 = (env "b" + env "a" * C ^ 2) / C ^ 2 by
      field_simp; ring]
    generalize hE : env "b" + env "a" * C ^ 2 = D at hq0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.7 #7: rewriting as the same integral. -/
theorem rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated.conditions
      rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated.body rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated.result
      rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated_holds_real : rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated_holds_complex : rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule012PowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.5.7 #8: rewriting as the same integral. -/
theorem rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated.conditions
      rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated.body rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated.result
      rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated_holds_real : rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated_holds_complex : rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule016SinPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.5.7 #13: rewriting as the same integral. -/
theorem rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated.conditions
      rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated.body rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated.result
      rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated_holds_real : rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated_holds_complex : rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule025TanPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_07Rule023TanPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_05_07Rule024TanPowerTimesSecPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.7 #23: lowering `m` by 2. -/
theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.body
      rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.result rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hW := right_ne_zero_of_mul hb50
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hb5c := left_ne_zero_of_mul hb50
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * I.tan (e + f * v)) hb2m.self_of_nhds
    (ht.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * P.pow (c * I.fn UnaryOperation.sec (e + f * v)) n) hb5.self_of_nhds
    ((K.hasDerivAt_comp_div (f := fun v => c * I.fn UnaryOperation.sec (e + f * v)) hb4.self_of_nhds
    (hse.const_mul _)).const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (b * P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n) p = W5
  generalize P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n = W4 at hW ⊢
  generalize P.pow (d * I.tan (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : p * n + m + -1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hb20 hb40 hb50 hb2c hb4c hb5c hl1 tri hc0 hs0
  grind

theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

/-- 4.5.7 #24: raising `m` by 2. -/
theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.body
      rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.result rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  have hW := right_ne_zero_of_mul hb50
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hb5c := left_ne_zero_of_mul hb50
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * I.tan (e + f * v)) hb2p.self_of_nhds
    (ht.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * P.pow
    (c * I.fn UnaryOperation.sec (e + f * v)) n) hb5.self_of_nhds ((K.hasDerivAt_comp_div
    (f := fun v => c * I.fn UnaryOperation.sec (e + f * v)) hb4.self_of_nhds (hse.const_mul _)).const_mul
    _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (b * P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n) p = W5
  generalize P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n = W4 at hW ⊢
  generalize P.pow (d * I.tan (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : p * n + m + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb40 hb50 hb2c hb4c hb5c hl1 tri hc0 hs0
  grind

theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_07Rule023TanPowerTimesSecPowerReduction_holds_complex : rubi04_05_07Rule023TanPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction, rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_07Rule023TanPowerTimesSecPowerReduction_holds_real : rubi04_05_07Rule023TanPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction, rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_07Rule023TanPowerTimesSecPowerReduction_holds_real_integer_exponents : rubi04_05_07Rule023TanPowerTimesSecPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_07Rule023TanPowerTimesSecPowerReduction, rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_05_07Rule023TanPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_07Rule024TanPowerTimesSecPowerReduction_holds_complex : rubi04_05_07Rule024TanPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction, rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_07Rule024TanPowerTimesSecPowerReduction_holds_real : rubi04_05_07Rule024TanPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction, rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_07Rule024TanPowerTimesSecPowerReduction_holds_real_integer_exponents : rubi04_05_07Rule024TanPowerTimesSecPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_07Rule024TanPowerTimesSecPowerReduction, rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_05_07Rule024TanPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy_holds_real_integer_exponents : rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate) rfl []
    (by simp [rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopy, rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate]) (by simp)
    rubi04_05_07Rule008OneOverQuadraticBinomialInSecReductionListCopyNondegenerate_holds_real_integer_exponents
