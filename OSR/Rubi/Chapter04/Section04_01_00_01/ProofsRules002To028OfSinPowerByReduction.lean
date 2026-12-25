module

public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus

def rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction with
  id := rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "m") (.int 1)), (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.conditions[0]! ∈ rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,em] at bound
  have hbnd : 1 < m := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hb
  have hden := gs _ (show rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction, Condition.Holds,Defined,eval,FieldInterpretation.real] at hden
  have hm1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.body) :
      (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.integrals[0]! ∈ rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.integrals by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate])
    norm_num [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.sin.const_mul (env "a")
    have v := phase.cos.const_mul (env "b")
    have gn : (env "b"*Real.cos (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.cos (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(-1)) (env "a"*Real.sin (env "e"+env "f"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((vp.const_mul (-env "a")).mul up).mul_const ((env "b"*env "f"*(env "m"+env "n"))⁻¹))
    have ans := explicit.add (slope.const_mul (env "a"^2*(env "m"+(-1))*(env "m"+env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := Toolkit.zpow_succ_eq_mul (env "b"*Real.cos (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-2)) (by intro h; omega)
      have sm2 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-1)) (by intro h; omega)
      rw [show m+(-2)+1 = m+(-1) by omega] at sm1
      rw [show m+(-1)+1 = m by omega] at sm2
      rw [show m+(-1)-1=m+(-2) by omega]
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction with
  id := rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "m") (.int 1)), (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.conditions[0]! ∈ rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,em] at bound
  have hbnd : 1 < m := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hb
  have hden := gs _ (show rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction, Condition.Holds,Defined,eval,FieldInterpretation.real] at hden
  have hm1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.body) :
      (m<0 → (env "a"*Real.cos (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.integrals[0]! ∈ rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.integrals by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate])
    norm_num [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.cos.const_mul (env "a")
    have v := phase.sin.const_mul (env "b")
    have gn : (env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.sin (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(-1)) (env "a"*Real.cos (env "e"+env "f"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((vp.const_mul (env "a")).mul up).mul_const ((env "b"*env "f"*(env "m"+env "n"))⁻¹))
    have ans := explicit.add (slope.const_mul (env "a"^2*(env "m"+(-1))*(env "m"+env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := Toolkit.zpow_succ_eq_mul (env "b"*Real.sin (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := Toolkit.zpow_succ_eq_mul (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-2)) (by intro h; omega)
      have sm2 := Toolkit.zpow_succ_eq_mul (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-1)) (by intro h; omega)
      rw [show m+(-2)+1 = m+(-1) by omega] at sm1
      rw [show m+(-1)+1 = m by omega] at sm2
      rw [show m+(-1)-1=m+(-2) by omega]
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction with
  id := rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "m")), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.conditions[0]! ∈ rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,em] at bound
  have hbnd : m < -1 := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hb
  have hden : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1 ≠ 0 by omega)
  have hm1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.body) :
      (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.integrals[0]! ∈ rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.integrals by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate])
    norm_num [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.sin.const_mul (env "a")
    have v := phase.cos.const_mul (env "b")
    have gn : (env "b"*Real.cos (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.cos (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(1)) (env "a"*Real.sin (env "e"+env "f"*t)) (Or.inl (pair.1 (by omega)))).comp t u
    have explicit := ((vp.mul up).mul_const ((env "a"*env "b"*env "f"*(env "m"+1))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "m"+env "n"+2)*(env "a"^2*(env "m"+1))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := Toolkit.zpow_succ_eq_mul (env "b"*Real.cos (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) m pair.1
      have sm2 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+1) (fun _ => pair.1 (by omega))
      rw [show m+1+1=m+2 by omega] at sm2
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction with
  id := rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "m")), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.conditions[0]! ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,em] at bound
  have hbnd : m < -1 := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hb
  have hden : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1 ≠ 0 by omega)
  have hm1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.body) :
      (m<0 → (env "a"*Real.cos (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.integrals[0]! ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.integrals by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate])
    norm_num [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.cos.const_mul (env "a")
    have v := phase.sin.const_mul (env "b")
    have gn : (env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.sin (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(1)) (env "a"*Real.cos (env "e"+env "f"*t)) (Or.inl (pair.1 (by omega)))).comp t u
    have explicit := (((vp.const_mul (-1:ℝ)).mul up).mul_const ((env "a"*env "b"*env "f"*(env "m"+1))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "m"+env "n"+2)*(env "a"^2*(env "m"+1))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := Toolkit.zpow_succ_eq_mul (env "b"*Real.sin (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := Toolkit.zpow_succ_eq_mul (env "a"*Real.cos (env "e"+env "f"*t)) m pair.1
      have sm2 := Toolkit.zpow_succ_eq_mul (env "a"*Real.cos (env "e"+env "f"*t)) (m+1) (fun _ => pair.1 (by omega))
      rw [show m+1+1=m+2 by omega] at sm2
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Evaluated Rubi integer test binding parameter m. -/
theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.conditions[2]! ∈ rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.conditions by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction])
  norm_num [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter m. -/
theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.conditions[2]! ∈ rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.conditions by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction])
  norm_num [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter m. -/
theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.conditions by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction])
  norm_num [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter m. -/
theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.conditions by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction])
  norm_num [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule003SinPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule003SinPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule003SinPowerReduction.conditions[1]! ∈ rubi04_01_01_01Rule003SinPowerReduction.conditions by simp [rubi04_01_01_01Rule003SinPowerReduction])
  norm_num [rubi04_01_01_01Rule003SinPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule004SinPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule004SinPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule004SinPowerReduction.conditions[1]! ∈ rubi04_01_01_01Rule004SinPowerReduction.conditions by simp [rubi04_01_01_01Rule004SinPowerReduction])
  norm_num [rubi04_01_01_01Rule004SinPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule010SinPowerRewriting_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule010SinPowerRewriting.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule010SinPowerRewriting.conditions[2]! ∈ rubi04_01_01_01Rule010SinPowerRewriting.conditions by simp [rubi04_01_01_01Rule010SinPowerRewriting])
  norm_num [rubi04_01_01_01Rule010SinPowerRewriting, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule019PowerOfLinearInSinReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule019PowerOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReduction.conditions by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction])
  norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule026PowerOfLinearInSinReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction])
  norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction with
  id := rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "m") (.int 1)), (.gt (.int (-1)) (.var "n")), (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))), (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bm := gs _ (show rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.conditions[0]! ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,em] at bm
  have hm2 : 1 < m := by exact_mod_cast bm
  have bn := gs _ (show rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bn
  have hn2 : n < -1 := by exact_mod_cast bn
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have q3 : intValue? (env "n"+(2:ℝ))=some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.body) : (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0 := by
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv
    exact mul_ne_zero (by grind) (by grind)
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul pair
  have nexp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.integrals[0]! ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.integrals by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have up0 := Toolkit.hasDerivAt_zpow_succ (phase.sin.const_mul (env "a")) (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at up0
    have vp := Toolkit.hasDerivAt_zpow_succ (phase.cos.const_mul (env "b")) n (fun _ => pair)
    have ans := (((up0.const_mul (-(env "a"))).mul vp).mul_const ((env "b"*env "f"*(env "n"+1))⁻¹))
    have D := ans.add (slope.const_mul ((env "a")^2*(env "m"+(-1))*((env "b")^2*(env "n"+1))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · have m1 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      have m2 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      have n1 := Toolkit.zpow_succ_eq_mul (env "b"*Real.cos (env "e"+env "f"*t)) n (fun _ => pair)
      have n2 := Toolkit.zpow_succ_eq_mul (env "b"*Real.cos (env "e"+env "f"*t)) (n+1) (fun _ => pair)
      rw [show m+(-2)+1=m+(-1) by omega] at m1
      rw [show m+(-1)+1=m by omega] at m2
      rw [show n+1+1=n+2 by omega] at n2
      simp only [m2,m1,n2,n1]
      push_cast
      rw [←em,←en]
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction with
  id := rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "m") (.int 1)), (.gt (.int (-1)) (.var "n")), (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))), (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate,rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate,rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bm := gs _ (show rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.conditions[0]! ∈ rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,em] at bm
  have hm2 : 1 < m := by exact_mod_cast bm
  have bn := gs _ (show rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bn
  have hn2 : n < -1 := by exact_mod_cast bn
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have q3 : intValue? (env "n"+(2:ℝ))=some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.body) : (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by
    norm_num [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate,rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv
    exact mul_ne_zero (by grind) (by grind)
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul pair
  have nexp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate,rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate,rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.integrals[0]! ∈ rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.integrals by simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate])
    norm_num [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate,rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have up0 := Toolkit.hasDerivAt_zpow_succ (phase.cos.const_mul (env "a")) (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at up0
    have vp := Toolkit.hasDerivAt_zpow_succ (phase.sin.const_mul (env "b")) n (fun _ => pair)
    have ans := (((up0.const_mul ((env "a"))).mul vp).mul_const ((env "b"*env "f"*(env "n"+1))⁻¹))
    have D := ans.add (slope.const_mul ((env "a")^2*(env "m"+(-1))*((env "b")^2*(env "n"+1))⁻¹))
    convert D using 1
    · have m1 := Toolkit.zpow_succ_eq_mul (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      have m2 := Toolkit.zpow_succ_eq_mul (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      have n1 := Toolkit.zpow_succ_eq_mul (env "b"*Real.sin (env "e"+env "f"*t)) n (fun _ => pair)
      have n2 := Toolkit.zpow_succ_eq_mul (env "b"*Real.sin (env "e"+env "f"*t)) (n+1) (fun _ => pair)
      rw [show m+(-2)+1=m+(-1) by omega] at m1
      rw [show m+(-1)+1=m by omega] at m2
      rw [show n+1+1=n+2 by omega] at n2
      simp only [m2,m1,n2,n1]
      push_cast
      rw [←em,←en]
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12862
  description := "RUBI 4.1.0.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:1" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#1"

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

set_option maxHeartbeats 1000000 in
theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.conditions rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "m" + env "n") + 2 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_3 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body →
      (m < 0 → (env "a" * Real.sin ((env "e" + (env "f" * w)))) ≠ 0) ∧
          (k < 0 → (env "b" * Real.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, emm1, emk1,
        Toolkit.intValue_real_neg_one] at h hn2_0 hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result) =
            fun w => ((((env "a" * Real.sin ((env "e" + (env "f" * w))))) ^ (m + 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body =
        ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m) *
        ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k) := by
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hr0c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 2 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr0
    have hn2_3c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (1) * hP + (-S^2) * hr0c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*Pk) * hP + (-C*Pk*S^2) * hr0c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (Pm*S*((m : ℤ) : ℝ) + Pm*S) * hP + (-Pm*S^3) * hr0c
      · have hdmm : (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*env "a"*env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            C*env "a"*env "b"*env "f"*Pk*Pm*S) * hP + (-C*env "a"*env "b"*env "f"*Pk*Pm*S^3) * hr0c

set_option maxHeartbeats 1000000 in
theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.conditions rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "m" + env "n") + 2 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_3 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body →
      (m < 0 → (env "a" * Complex.sin ((env "e" + (env "f" * w)))) ≠ 0) ∧
          (k < 0 → (env "b" * Complex.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, emm1, emk1,
        Toolkit.intValue_complex_neg_one] at h hn2_0 hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result) =
            fun w => ((((env "a" * Complex.sin ((env "e" + (env "f" * w))))) ^ (m + 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body =
        ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m) *
        ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k) := by
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hr0c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 2 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr0
    have hn2_3c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (1) * hP + (-S^2) * hr0c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*Pk) * hP + (-C*Pk*S^2) * hr0c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (Pm*S*((m : ℤ) : ℂ) + Pm*S) * hP + (-Pm*S^3) * hr0c
      · have hdmm : (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*env "a"*env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            C*env "a"*env "b"*env "f"*Pk*Pm*S) * hP + (-C*env "a"*env "b"*env "f"*Pk*Pm*S^3) * hr0c

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.1 #21: the prefactor `(b cos)ⁿ (b sec)ⁿ` is locally constant. -/
theorem rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.conditions
    rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.body rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.result
      rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2, h3⟩ := hF
  simp only [fc.sec_eq] at *
  have h4 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.cos (e + f * x)) n :=
    h3.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  refine ⟨⟨h1, h4, h4.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨h4, h2, h3⟩, ?_⟩⟩
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero (Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.cos (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h4.self_of_nhds h3.self_of_nhds) h ?_
  have n1 := A.ne_zero _ _ h4.self_of_nhds
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4101r18` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #18: raising `n` by 2. -/
theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.sec (e + f * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4101r19` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #19: lowering `m` by 2. -/
theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + (-1)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-1)) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4101r15` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.0.1 #15: lowering `m` by 2 and `n` by 2. -/
theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + (-1)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-1)) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4101r20` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #20: raising `m` by 2. -/
theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4101r16` with the conditions `f ≠ 0` and `m - n ≠ 0`. -/
def rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule022SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule022SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #16: raising `n` by 2. -/
theorem rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule022SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.sec (e + f * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4101r17` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #17: raising `m` by 2 and `n` by 2. -/
theorem rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬a ^ 2 = 0 := by grind
  have hg5 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.sec (e + f * v))
    hd4.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm
  _root_.OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #1: closed form. -/
theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.conditions
      rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body
      rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hb1p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
  grind

theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_complex : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.0.1 #5: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.body
      rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.result rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hb1m.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hg1 hg2 hg3 hb10 hb20 hl1 hl2
  grind

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.1 #6: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.body
      rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.result rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v)) hb1m.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v))
    hb2p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hg1 hg2 hg3 hb10 hb20 hl1 hl2
  grind

theorem rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.1 #7: lowering `m` by 2. -/
theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.body
      rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.result rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hb10 hb20 hl1
  grind

theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.1 #8: lowering `m` by 2. -/
theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.body
      rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.result rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v))
    hb1m.self_of_nhds (hc.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hb10 hb20 hl1
  grind

theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.1 #9: raising `m` by 2. -/
theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.body
      rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.result rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hl1
  grind

theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.1 #10: raising `m` by 2. -/
theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.body
      rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.result rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v))
    hb1p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hl1
  grind

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.x rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.conditions rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.body rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.result
      rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.integrals rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.var (m := "a") (by decide) (by
      decide)) (.var (m := "f") (by decide) (by decide))) (mul_ne_zero h0a h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hcos, 1, env "a", 1, one_ne_zero, h0a, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * I.sin u) (env "a" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "a" * I.sin u) "x" = env "a" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * I.sin u := congrArg (fun w => env
      "a" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - (env "a" * I.sin u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vcos hn (.of_equalValues (.pow (.expression_to_variable
      (hT.trans hy.symm)) (S.var (by decide)) (by decide)))) (.pow K (.sub_square_div K hy h0a
      ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit
      (-1)) (.lit 1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution .real :=
  rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution .complex :=
  rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.x rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.conditions rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.body rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.result
      rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.integrals rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "a") (by decide) (by
      decide)) (.var (m := "f") (by decide) (by decide))) (mul_ne_zero h0a h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hsin, 1, env "a", 1, one_ne_zero, h0a, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * I.cos u) (env "a" * I.cos u) (one_mul _)
    have hy : Function.update env "x" (env "a" * I.cos u) "x" = env "a" * I.cos u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .cos (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * I.cos u := congrArg (fun w => env
      "a" * I.cos w) hφ
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - (env "a" * I.cos u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vsin hn (.of_equalValues (.pow (.expression_to_variable
      (hT.trans hy.symm)) (S.var (by decide)) (by decide)))) (.pow K (.sub_square_div K hy h0a
      ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit
      (-1)) (.lit 1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution .real :=
  rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution .complex :=
  rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.conditions rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.body rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.result rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = n - 2 := by linear_combination hq1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := a * I.sin (e + f * x)) (e := (n - 2) + 1) (r := P.pow (a * I.sin
      (e + f * x)) (n - 2) * (a * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + -1 * 1) (r := P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a * I.sin (e + f * x)) (e := (n - 2) + 1 + -1) (r := P.pow (a * I.sin
      (e + f * x)) (n - 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (b * I.fn .sec (e + f * x)) n * ((b * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n - 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * f * ((n - 2) + 1) ≠ 0 := by
    rw [show a * f * ((n - 2) + 1) = (n - 1) * a * f by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H3)
  refine ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.sin (e + f * x)) (n - 2) * P.pow (b * I.fn .sec
      (e + f * x)) n * I.sin (e + f * x)) / I.fn .sec (e + f * x)) (L.fn.tan_eq_sin_mul_sec (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.sin (e + f * x)) (n - 2) * P.pow (b * I.fn .sec
      (e + f * x)) n) / I.fn .sec (e + f * x)) (L.fn.cos_eq_inv_sec (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub (P.pow (a * I.sin (e + f * x)) (n - 2) * P.pow (b * I.fn .sec
      (e + f * x)) n) (L.fn.sin_sq_eq_one_sub_inv_sec_sq (e + f * x)) ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H8)
  have hn3 : (n - 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.fn .sec (e + f * x) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize P.pow (a * X1) (n - 2) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.tan (e + f * x) = X6 at *
  generalize eD1 : (n - 2) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_real : rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.HoldsForAllExponents .real := (rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_complex : rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.HoldsForAllExponents .complex :=
    (rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.conditions rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.body rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.result rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + 1) (r := P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x))) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hc1 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn1)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (b * I.cos (e + f * x)) (n + 1) ((P.pow (b * I.fn .sec (e + f * x)) n *
      (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1)) := (Mo.mul (Mo.inv hp1) hc1).congr
      (by have hz0 : b ≠ 0 := hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1) * (b * I.cos
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + 1 + -1) (r := P.pow (b * I.fn .sec
      (e + f * x)) n) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1) * (b * I.cos
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hx1 : P.pow (b * I.fn .sec (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx2 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H2)
  have hx3 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H2)
  have hn4 : (P.pow (b * I.fn .sec (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2)
      (n + 1) * (b * I.cos (e + f * x))⁻¹ ≠ 0 := by
    rw [show (P.pow (b * I.fn .sec (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2)
        (n + 1) * (b * I.cos (e + f * x))⁻¹ = (P.pow (b ^ 2) (n + 1)) / (P.pow (b * I.fn .sec
        (e + f * x)) n * I.cos (e + f * x) * I.fn .sec (e + f * x) * b ^ 2) by
        (generalize P.pow (b ^ 2) (n + 1) = X6 at *; generalize I.cos
          (e + f * x) = X5 at *; generalize P.pow (b * I.fn .sec
          (e + f * x)) n = X4 at *; generalize I.fn .sec (e + f * x) = X2 at *; field_simp <;>
          ring)]
    exact div_ne_zero ((L.pow_ne hc1.1)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.pow_ne H3))
        ((L.fn.sec_ne _ H2))) ((L.fn.sec_ne_zero H2))) (pow_ne_zero _ hn1))
  have hn5 : b ^ 2 ≠ 0 := by
    rw [show b ^ 2 = b ^ 2 by ring]
    exact pow_ne_zero _ hn1
  refine ⟨⟨H1, hp5.1, hn4⟩, ⟨⟨⟨hn5, hp2.1⟩, H2, hp1.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H2 rfl⟩,
      fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (b ^ 2) (n + 1) * f * ψ * (n + 1)) / b ^ 2) (L.fn.tan_eq_sin_mul_sec
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((I.fn .sec (e + f * x) * (P.pow (a * I.sin (e + f * x)) m * P.pow
      (b * I.fn .sec (e + f * x)) n * b ^ 2 * I.cos (e + f * x) + P.pow (b ^ 2)
      (n + 1) * f * n * I.sin (e + f * x) * ψ + P.pow (b ^ 2) (n + 1) * f * I.sin
      (e + f * x) * ψ)) / (I.cos (e + f * x) * b ^ 2)) (L.fn.cos_eq_inv_sec (e + f * x)) ?_
  have hc2 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn1)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (b ^ 2) (n + 1) (P.pow (b ^ 2) (n + 1)) := hc2.congr (by
      have hz0 : b ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := b ^ 2) (e := n + 1) (r := P.pow (b ^ 2) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx4 : P.pow (b ^ 2) (n + 1) ≠ 0 := (L.pow_ne hc1.1)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.fn .sec (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (b ^ 2) (n + 1) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.HoldsForAllExponents .real := rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_holds_complex : rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_holds_real : rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction_holds_complex : rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction_holds_real : rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction_holds_complex : rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction_holds_real : rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction_holds_complex : rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction_holds_real : rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction_holds_complex : rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction_holds_real : rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction_holds_complex : rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction_holds_real : rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_complex_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_complex : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_real : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_real_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_real
