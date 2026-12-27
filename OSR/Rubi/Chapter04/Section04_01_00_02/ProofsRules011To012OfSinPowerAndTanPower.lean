module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : m < -1 := by rw [em] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have Breg (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.body)
      (neg : n-1<0) : (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    have hsin := right_ne_zero_of_mul (H.2.1 (by omega))
    have htan : Real.tan (env "e"+env "f"*v) ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin H.1
    by_cases nn : n=0
    · exact mul_ne_zero (hscale.resolve_right (by rw [en,nn]; simp)) htan
    · exact H.2.2 (by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have bn := Breg v hv
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have sn := right_ne_zero_of_mul (pair.2.1 (by omega))
    have u : HasDerivAt (fun v => env "a"*Real.sin (env "e"+env "f"*v))
        ((env "a"*Real.sin (env "e"+env "f"*t))*(env "f"*Real.cos (env "e"+env "f"*t)/Real.sin (env "e"+env "f"*t))) t := by
      apply (phase.sin.const_mul _).congr_deriv
      field_simp
    have v : HasDerivAt (fun y => env "b"*Real.tan (env "e"+env "f"*y))
        ((env "b"*Real.tan (env "e"+env "f"*t))*(env "f"/(Real.sin (env "e"+env "f"*t)*Real.cos (env "e"+env "f"*t)))) t := by
      apply (((Real.hasDerivAt_tan pair.1).comp t phase).const_mul _).congr_deriv
      rw [Real.tan_eq_sin_div_cos]
      field_simp [pair.1,sn]
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+2) (fun _ => pair.2.1 (by omega))
    have vp := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative v (n+(-1)) (Breg t source.self_of_nhds)
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "a")^2*(env "f")*((env "m")+(env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+2)*((env "a")^2*((env "m")+(env "n")+1))⁻¹))
    convert ans using 1
    · push_cast
      have stepm5 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn4 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => (Breg t source.self_of_nhds h))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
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

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.0.2 #10: `(a sin)^m tan^n = (a sin)^(m+n) / (a^n cos^n)` for an integer `n`, where `m` is
not an integer. -/
theorem rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting_holds_real : rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.conditions
    rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.result
      rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_01.real_sin_eq, Section04_01.real_cos_eq, Section04_01.real_tan_eq, Section04_01.real_tanDefined_iff] at *
  obtain ⟨⟨j, hj⟩, hni⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hj
  subst hj
  obtain ⟨hS, hC, hT⟩ := hF
  have hS : ∀ᶠ x in 𝓝 t, 0 < a * Real.sin (e + f * x) :=
    hS.mono fun x h => h.resolve_right fun ⟨_, k, hk⟩ => hni k ((FieldInterpretation.real.toInt?_eq _ _).2 hk)
  have ha : a ≠ 0 := fun h => by have := hS.self_of_nhds; rw [h, zero_mul] at this; exact this.false
  refine ⟨⟨hS.mono fun x h => Or.inl h, hC.mono fun x h => Or.inr ⟨h, j, rfl⟩,
    hC.mono fun x h => Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ h)⟩,
    fun Φ i1 => ⟨⟨Or.inr ⟨ha, j, rfl⟩, Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ ha)⟩,
      (i1.const_mul _).congr_deriv ?_⟩⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  have hsn : Real.sin (e + f * t) ≠ 0 := right_ne_zero_of_mul hs.ne'
  rw [Real.rpow_add hs, Real.tan_eq_sin_div_cos]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, div_zpow]
  generalize (a * Real.sin (e + f * t)) ^ m = U
  have := zpow_ne_zero j ha
  have := zpow_ne_zero j hc
  have := zpow_ne_zero j hsn
  field_simp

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

/-- 4.1.0.2 #11: raising `m` by 2. -/
theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hb1c := left_ne_zero_of_mul hb10
  have hb3c := left_ne_zero_of_mul hb30
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hb1q.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb3m.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb10, K.pow_add_neg_one _ hb30]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.tan (e + f * t)) n = W
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30 hb1c hb3c hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents
