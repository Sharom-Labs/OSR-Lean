module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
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

def rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hscale := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : 1 < m := by
    rcases bound1 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n=1 := by
        exact_mod_cast (show 2*(n:ℝ)=1 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")^2*((env "m")+(-2))*((env "m")+(env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      simp only [stepn5,stepm4,stepm3]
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

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[4]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction])
  norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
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

/-- 4.1.0.2 #25: lowering `m` by 2. -/
theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 : ¬m = 0 := by
    rcases hl1 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40]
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
  clear hn1 hn2 hn3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents
