module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #21: rewriting as another integral. -/
theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions
      rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body
      rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn4, hn5, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn3 hn4 hn5 hb20
  grind

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body
    rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn3_0, hn3_1,
        hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (((env "c") ^ 2 + ((-1) * (env "d") ^ 2)) +
        (((2 * env "c") * env "d") * Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result) =
            fun w => (((env "d") ^ 2 *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.tan ((env "e" + (env "f" * t)))))) ^ 2 := by
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body
    rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn3_0, hn3_1,
        hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (((env "c") ^ 2 + ((-1) * (env "d") ^ 2)) +
        (((2 * env "c") * env "d") * Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result) =
            fun w => (((env "d") ^ 2 *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * t)))))) ^ 2 := by
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

end

end OSR.Rubi
