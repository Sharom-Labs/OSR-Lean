module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #17: the residual version of #13. -/
theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hc1, hp3⟩ := hcs
  have hc : c ^ 2 ≠ 0 := pow_ne_zero 2 hc1
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(b * e * g * (p + 2) + -(c * (e * f + d * g) * (2 * p + 3)))) (2 * c * e * g * (p + 1))
      t)).const_mul (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹).add
    (hΦ.const_mul ((b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c *
      (2 * c * d * f + -(b * (e * f + d * g))) * (2 * p + 3)) * (2 * c ^ 2 * (2 * p + 3))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp3)
  generalize (2 * c ^ 2 * (2 * p + 3))⁻¹ = k1 at hk1 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hk : k1 = (p + 1) * k0 := by linear_combination ((p + 1) * k0) * hk1 - k1 * hk0
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 -
    (b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c * (2 * c * d * f + -(b * (e * f + d * g)))
    * (2 * p + 3)) * W * hk

theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

set_option maxHeartbeats 400000 in
theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.conditions rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body
    rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals
  intro env hc t hF
  have hn2_1 : env "c" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_2 : env "p" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_3 : (2 * env "p") + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m)) t :=
        by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result) =
            fun w => ((((-1) *
            (((((env "b" * env "e") * env "g") * (env "p" + 2)) +
            ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
            ((2 * env "p") + 3))) +
            ((((((-2) * env "c") * env "e") * env "g") * (env "p" + 1)) * w))) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            ((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹) +
            (((((((env "b") ^ 2 * env "e") * env "g") * (env "p" + 2)) +
            (((((-2) * env "a") * env "c") * env "e") * env "g")) +
            ((env "c" *
            ((((2 * env "c") * env "d") * env "f") +
            (((-1) * env "b") * ((env "e" * env "f") + (env "d" * env "g"))))) *
            ((2 * env "p") + 3))) * (((2 * (env "c") ^ 2) * ((2 * env "p") + 3)))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body =
        ((env "d" + (env "e" * t)) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) := by
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t (((((env "b" * env "e") *
        env "g") * (env "p" + 2)) +
        ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
        ((2 * env "p") + 3))))).add ((hasDerivAt_const t ((((((-2) * env "c") * env "e") *
        env "g") *
        (env "p" + 1)))).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    have hn2_3c : (2 * ((m : ℤ) : ℝ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      field_simp
      ring
    · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
      have hdn0 : ((m : ℤ) : ℝ) * 2 + 3 ≠ 0 := fun h0 => hn2_3c (by linear_combination (1) * h0)
      field_simp
      ring

set_option maxHeartbeats 400000 in
theorem rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.conditions rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body
    rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals
  intro env hc t hF
  have hn2_1 : env "c" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_2 : env "p" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  have hn2_3 : (2 * env "p") + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction])
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m)) t :=
        by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.result) =
            fun w => ((((-1) *
            (((((env "b" * env "e") * env "g") * (env "p" + 2)) +
            ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
            ((2 * env "p") + 3))) +
            ((((((-2) * env "c") * env "e") * env "g") * (env "p" + 1)) * w))) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            ((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹) +
            (((((((env "b") ^ 2 * env "e") * env "g") * (env "p" + 2)) +
            (((((-2) * env "a") * env "c") * env "e") * env "g")) +
            ((env "c" *
            ((((2 * env "c") * env "d") * env "f") +
            (((-1) * env "b") * ((env "e" * env "f") + (env "d" * env "g"))))) *
            ((2 * env "p") + 3))) * (((2 * (env "c") ^ 2) * ((2 * env "p") + 3)))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction.body =
        ((env "d" + (env "e" * t)) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) := by
      simp [rubi01_02_01_03Version4_16Rule017TwoLinearsTimesQuadraticPowerReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t (((((env "b" * env "e") *
        env "g") * (env "p" + 2)) +
        ((((-1) * env "c") * ((env "e" * env "f") + (env "d" * env "g"))) *
        ((2 * env "p") + 3))))).add ((hasDerivAt_const t ((((((-2) * env "c") * env "e") *
        env "g") *
        (env "p" + 1)))).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * (env "c") ^ 2) * (env "p" + 1)) * ((2 * env "p") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    have hn2_3c : (2 * ((m : ℤ) : ℂ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      field_simp
      ring
    · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
          (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
      have hdn0 : ((m : ℤ) : ℂ) * 2 + 3 ≠ 0 := fun h0 => hn2_3c (by linear_combination (1) * h0)
      field_simp
      ring

end

end OSR.Rubi
