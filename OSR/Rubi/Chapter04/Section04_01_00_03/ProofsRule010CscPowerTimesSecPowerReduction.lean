module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction with
  id := rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[0]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[1]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0))) ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*RealFunctions.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.body)
      (neg : m-1 < 0) : (env "a"*RealFunctions.csc (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : m=0
    · have hscale' := hscale.resolve_right (by rw [em,h]; simp)
      exact mul_ne_zero hscale' (by simp [RealFunctions.csc,H.1])
    · exact H.2.2.1 (by omega)
  have pair := point t source.self_of_nhds
  have scaleNZ := left_ne_zero_of_mul (pair.2.2.2 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.integrals[0]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.integrals by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "a") pair.1
    have v := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "b") pair.2.1
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have vp := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative v (n+(1)) (fun h => pair.2.2.2 (by omega))
    have explicit := (((up.const_mul (-(env "a"))).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n")+1)*((env "b")^2*((env "m")+(env "n")))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have stepm4 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*RealFunctions.sec (env "e"+env "f"*t)) n (fun h => pair.2.2.2 (by omega))
      have stepn6 := Toolkit.zpow_succ_eq_mul (env "b"*RealFunctions.sec (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2.2 (by omega))
      rw [show (n+(1))+1=(n+(2)) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,RealFunctions.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[2]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[3]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #10: raising `n` by 2. -/
theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.body
      rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.result rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4p.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_holds_real_integer_exponents : rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents
