module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_real_integer_exponents : rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.conditions rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.body
    rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.result rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.integrals
  intro env hc t hF
  have hn3_0 : env "d" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "d") (.int 0)) (by simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy])
  have hn3_2 : env "n" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 2)) (.int 0)) (by simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy])
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "c" + env "d" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, hn3_0, hn3_1,
        hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" +
        (env "d" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "b" * env "c") * env "C") +
        (((((-1) * env "a") * env "A") * env "d") * (env "n" + 2))) +
        (((((-1) * ((env "A" * env "b") + (((-1) * env "b") * env "C"))) * env "d") *
        (env "n" + 2)) * Real.tan ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((env "a" * env "C") * env "d") * (env "n" + 2)) +
        ((((-1) * env "b") * env "c") * env "C"))) *
        (Real.tan ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.result) =
            fun w => ((((env "b" * env "C") * Real.tan ((env "e" + (env "f" * w)))) *
            ((env "c" + (env "d" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "d" * env "f") * (env "n" + 2)))⁻¹) +
            (((-1) * ((env "d" * (env "n" + 2)))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t))))) *
        ((env "c" + (env "d" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "A" + (env "C" * (Real.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "c" + env "d" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "c" + env "d" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "d")).const_add (env "c")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine ((((hT.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_complex_integer_exponents : rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.conditions rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.body
    rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.result rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.integrals
  intro env hc t hF
  have hn3_0 : env "d" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "d") (.int 0)) (by simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy])
  have hn3_2 : env "n" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 2)) (.int 0)) (by simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy])
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "c" + env "d" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, hn3_0, hn3_1,
        hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" +
        (env "d" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "b" * env "c") * env "C") +
        (((((-1) * env "a") * env "A") * env "d") * (env "n" + 2))) +
        (((((-1) * ((env "A" * env "b") + (((-1) * env "b") * env "C"))) * env "d") *
        (env "n" + 2)) * Complex.tan ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((env "a" * env "C") * env "d") * (env "n" + 2)) +
        ((((-1) * env "b") * env "c") * env "C"))) *
        (Complex.tan ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.result) =
            fun w => ((((env "b" * env "C") * Complex.tan ((env "e" + (env "f" * w)))) *
            ((env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "d" * env "f") * (env "n" + 2)))⁻¹) +
            (((-1) * ((env "d" * (env "n" + 2)))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t))))) *
        ((env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "A" + (env "C" * (Complex.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "c" + env "d" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "c" + env "d" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "d")).const_add (env "c")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine ((((hT.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℂ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.3.4.2 #7: rewriting as another integral. -/
theorem rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.conditions
      rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.body
      rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.result rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((ht.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.tan (e + f * v))
    hb2p.self_of_nhds ((ht.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn3 hn4 hn5 hb20
  grind

theorem rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_real : rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.HoldsForAllExponents .real :=
  rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_complex : rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

end

end OSR.Rubi
