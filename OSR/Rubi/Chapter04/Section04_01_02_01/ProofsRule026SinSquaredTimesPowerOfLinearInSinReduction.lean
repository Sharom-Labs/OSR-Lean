module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #26: rewriting as another integral. -/
theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.conditions
      rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body
      rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body
    rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hf : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hm2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, hb, hf, hm2] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * (env "m" + 1) - env "a" * Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result) = fun w => -1 * Real.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Real.sin (env "e" + env "f" * w)) ^ (m + 1) *
            (env "b" * env "f" * (env "m" + 2))⁻¹ + (env "b" * (env "m" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body =
        (Real.sin (env "e" + env "f" * t)) ^ 2 *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m := by
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm2c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "b"*P*((m : ℤ) : ℝ) - env "b"*P) * hP

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_complex_integer_exponents : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body
    rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hf : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hm2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, hb, hf, hm2] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * (env "m" + 1) - env "a" * Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result) = fun w => -1 * Complex.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Complex.sin (env "e" + env "f" * w)) ^ (m + 1) *
            (env "b" * env "f" * (env "m" + 2))⁻¹ + (env "b" * (env "m" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body =
        (Complex.sin (env "e" + env "f" * t)) ^ 2 *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m := by
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm2c : ((m : ℤ) : ℂ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "b"*P*((m : ℤ) : ℂ) - env "b"*P) * hP

end

end OSR.Rubi
