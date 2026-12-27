module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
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

def rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have bnd1 : 1 < m := by
    rcases bound2 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n = -3 := by
        exact_mod_cast (show 2*(n:ℝ) = -3 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul (pair.2.2 (by omega))
  have hn1 : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "a")^2*((env "m")+(-2))*((env "b")^2*((env "n")+1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      have stepn6 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2 (by omega))
      rw [show n+(1)+1=n+(2) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4,stepm3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[4]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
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

/-- 4.1.0.2 #20: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 : ¬m = 0 := by
    rcases hl2 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 hl2 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.x rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.conditions rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.body rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.result
      rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.integrals rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hcos, hcos, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (.app2 _ (S.var (by
      decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K
      (.add_square_var K hy ⟨trivial, Int.cast_one⟩ q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by
      decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution .real :=
  rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions whose integrand is a monomial in two functions -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents
