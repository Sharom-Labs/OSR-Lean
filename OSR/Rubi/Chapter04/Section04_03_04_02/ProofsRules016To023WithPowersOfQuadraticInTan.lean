module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_integrand_eq_result_algebraically {K : Type} [Field K] (a b A B C w z : K)
    (g : a^2+b^2 ≠ 0) (hn : a+b*z ≠ 0) :
    ((w * ((A + (B * z)) + (C * (z ^ 2)))) * ((a + (b * z)))⁻¹) = (((1 * (((a ^ 2) + (b ^ 2)))⁻¹) * (w * (((b * B) + (a * (A + (-1 * C)))) + (((a * B) + ((-1 * b) * (A + (-1 * C)))) * z)))) + (((((A * (b ^ 2)) + (((-1 * a) * b) * B)) + ((a ^ 2) * C)) * (((a ^ 2) + (b ^ 2)))⁻¹) * ((w * (1 + (z ^ 2))) * ((a + (b * z)))⁻¹))) := by
  generalize hL : a+b*z = L at hn ⊢
  generalize hP : a^2+b^2 = P at g ⊢
  field_simp [g,hn]
  subst L P
  ring

theorem rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_holds_real_integer_exponents : rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.body (rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.integrals[0]!).2 (rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummand rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.result) (Section04.leftFactorOfSecondSummand rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.conditions[0]! ∈ rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  norm_num [rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion, Section04.leftFactorOfFirstSummand, Section04.leftFactorOfSecondSummand, Toolkit.leftFactorOrZero, Defined, eval, FieldInterpretation.real, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "A") (env "B") (env "C") ((env "c" + env "d" * Real.tan (env "e" + env "f"*t)) ^ n) (Real.tan (env "e" + env "f"*t)) g hn using 1
  ring

theorem rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_integrand_eq_result_algebraically {K : Type} [Field K] (a b A C w z : K)
    (g : a^2+b^2 ≠ 0) (hn : a+b*z ≠ 0) :
    ((w * (A + (C * (z ^ 2)))) * ((a + (b * z)))⁻¹) = (((1 * (((a ^ 2) + (b ^ 2)))⁻¹) * (w * ((a * (A + (-1 * C))) + ((-1 * ((A * b) + ((-1 * b) * C))) * z)))) + ((((A * (b ^ 2)) + ((a ^ 2) * C)) * (((a ^ 2) + (b ^ 2)))⁻¹) * ((w * (1 + (z ^ 2))) * ((a + (b * z)))⁻¹))) := by
  generalize hL : a+b*z = L at hn ⊢
  generalize hP : a^2+b^2 = P at g ⊢
  field_simp [g,hn]
  subst L P
  ring

theorem rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_holds_real_integer_exponents : rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.body (rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.integrals[0]!).2 (rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummand rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.result) (Section04.leftFactorOfSecondSummand rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.conditions[0]! ∈ rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  norm_num [rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion, Section04.leftFactorOfFirstSummand, Section04.leftFactorOfSecondSummand, Toolkit.leftFactorOrZero, Defined, eval, FieldInterpretation.real, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "A") (env "C") ((env "c" + env "d" * Real.tan (env "e" + env "f"*t)) ^ n) (Real.tan (env "e" + env "f"*t)) g hn using 1
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.body rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.result rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * ((env "A" * env "c") + ((-1 : ℝ) * env "c" * env "C") + (env "B" * env "d"))) + (env "b" * ((env "B" * env "c") + ((-1 : ℝ) * env "A" * env "d") + (env "C" * env "d")))) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul (((env "A" * (env "b" ^ 2)) + ((-1 : ℝ) * env "a" * env "b" * env "B") + ((env "a" ^ 2) * env "C")) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℝ) * (((env "c" ^ 2) * env "C") + ((-1 : ℝ) * env "B" * env "c" * env "d") + (env "A" * (env "d" ^ 2))) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.body rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.result rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * ((env "A" * env "c") + ((-1 : ℂ) * env "c" * env "C") + (env "B" * env "d"))) + (env "b" * ((env "B" * env "c") + ((-1 : ℂ) * env "A" * env "d") + (env "C" * env "d")))) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul (((env "A" * (env "b" ^ 2)) + ((-1 : ℂ) * env "a" * env "b" * env "B") + ((env "a" ^ 2) * env "C")) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℂ) * (((env "c" ^ 2) * env "C") + ((-1 : ℂ) * env "B" * env "c" * env "d") + (env "A" * (env "d" ^ 2))) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals ring1
    · simp [rubi04_03_04_02Rule020QuadraticInTanOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.body rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.result rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * ((env "A" * env "c") + ((-1 : ℝ) * env "c" * env "C"))) + ((-1 : ℝ) * env "b" * ((env "A" * env "d") + ((-1 : ℝ) * env "C" * env "d")))) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul (((env "A" * (env "b" ^ 2)) + ((env "a" ^ 2) * env "C")) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℝ) * (((env "c" ^ 2) * env "C") + (env "A" * (env "d" ^ 2))) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.body rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.result rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * ((env "A" * env "c") + ((-1 : ℂ) * env "c" * env "C"))) + ((-1 : ℂ) * env "b" * ((env "A" * env "d") + ((-1 : ℂ) * env "C" * env "d")))) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul (((env "A" * (env "b" ^ 2)) + ((env "a" ^ 2) * env "C")) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℂ) * (((env "c" ^ 2) * env "C") + (env "A" * (env "d" ^ 2))) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals ring1
    · simp [rubi04_03_04_02Rule021QuadraticBinomialInTanOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_04_02Rule001TwoPowersOfLinearInTanTimesQuadraticInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_02Rule015TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_02Rule014TwoPowersOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_02Rule002TwoPowersOfLinearInTanTimesQuadraticBinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule006LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.4.2 #23: splitting into two integrals. -/
theorem rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.conditions rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.body
      rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.result rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  have hn2 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hz5 : a + b * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn2 hb20 hb50
  grind

theorem rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_holds_real : rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_holds_complex : rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.3.4.2 #22: splitting into two integrals. -/
theorem rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.conditions rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.body
      rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.result rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz5 : a + b * tn = z5 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  field_simp
  subst hw2 hz5
  clear hcs hb50
  grind

theorem rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_holds_real : rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_holds_complex : rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
