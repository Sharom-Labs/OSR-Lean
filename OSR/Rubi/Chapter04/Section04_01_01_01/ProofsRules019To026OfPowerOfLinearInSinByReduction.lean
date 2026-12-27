module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule019PowerOfLinearInSinReduction with
  id := rubi04_01_01_01Rule019PowerOfLinearInSinReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

def rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule026PowerOfLinearInSinReduction with
  id := rubi04_01_01_01Rule026PowerOfLinearInSinReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule019PowerOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have rel := gs _ (show rubi04_01_01_01Rule019PowerOfLinearInSinReduction.conditions[0]! ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at rel
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule019PowerOfLinearInSinReduction.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => src h
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have an : env "a" ≠ 0 := by
    intro h
    have hh := point t source.self_of_nhds (by omega)
    have b : env "b" = 0 := by rw [h] at rel; nlinarith [sq_nonneg (env "b")]
    simp [h,b] at hh
  have kn2 : 2*env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule019PowerOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := (((co.const_mul (env "b")).mul powU).mul_const ((env "a"*env "d"*(2*env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+1)*(env "a"*(2*env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      have step0 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k-1) (fun _ => nz)
      rw [sub_add_cancel] at step0
      simp only [step2,step1,step0]
      rw [←en]
      field_simp
      ring_nf at *
      grind

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule026PowerOfLinearInSinReduction.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => src h
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule026PowerOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.1 #19: raising `n` by 1. -/
theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.body
      rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

/-- 4.1.1.1 #26: lowering `n` by 2. -/
theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.body
      rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hg1 hb10 hl1
  grind

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction_holds_complex : rubi04_01_01_01Rule019PowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction, rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction_holds_real : rubi04_01_01_01Rule019PowerOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction, rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_01_01Rule019PowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction, rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction_holds_complex : rubi04_01_01_01Rule026PowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction_holds_real : rubi04_01_01_01Rule026PowerOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_01_01Rule026PowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents
