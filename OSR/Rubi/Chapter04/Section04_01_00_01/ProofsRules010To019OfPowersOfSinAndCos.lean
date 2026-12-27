module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.conditions by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction])
  norm_num [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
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

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_holds_complex : rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_holds_real : rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents
