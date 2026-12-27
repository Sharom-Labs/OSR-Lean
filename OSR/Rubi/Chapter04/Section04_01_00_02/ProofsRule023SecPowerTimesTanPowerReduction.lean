module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : 1 < n := by rw [en] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u m (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v (n+(-2)) (fun h => False.elim (by omega))
    rw [show n + (-2) + 1 = n + (-1) by omega] at vp0
    have vp := vp0
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "b")^2*((env "n")+(-1))*((env "m")+(env "n")+(-1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepn3 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show n+(-2)+1=n+(-1) by omega] at stepn3
      have stepn4 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepn3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm
  _root_.OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #23: lowering `n` by 2. -/
theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents
