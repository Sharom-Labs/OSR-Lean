module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.5.2 #15: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_real : rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.conditions
    rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.body rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.result
      rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 7.5.2 #16: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_real : rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.conditions
    rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.body rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.result
      rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_arcsinh_eq] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 7.5.2 #19: `exp (arsinh u) = u + √(1 + u²)`. -/
theorem rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion_holds_real : rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.conditions
    rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.body rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.result
      rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.integrals
  intro env hcs t hF
  simp [rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, -⟩ := hF
  have a0 : a ≠ 0 := left_ne_zero_of_mul
    (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  have hb : ∀ᶠ x in 𝓝 t, x ^ p ≠ 0 :=
    h2.mono fun x h => right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  have hm : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined x (2 * p) ∧ x ^ (2 * p) = (x ^ p) ^ 2 := by
    filter_upwards [h1] with x h
    have h' := PowerAlgebraLaws.real.mul_int x p 2 h
    rw [mul_comm 2 p]
    exact ⟨by simpa using h'.1, by simpa [Toolkit.real_pow_eq] using h'.2⟩
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + (a ^ 2 * x ^ (2 * p))⁻¹ := by
    filter_upwards [hm] with x h
    rw [h.2]
    positivity
  have hn : ∀ᶠ x in 𝓝 t, ¬a ^ 2 = 0 ∧ ¬x ^ (2 * p) = 0 ∨ (0 < a ^ 2 * x ^ (2 * p) ∨
      a ^ 2 * x ^ (2 * p) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) := by
    filter_upwards [hm, hb] with x h h'
    refine Or.inl ⟨pow_ne_zero 2 a0, ?_⟩
    rw [h.2]
    exact pow_ne_zero 2 h'
  refine ⟨⟨⟨h1, hb.mono fun x h => Or.inl h⟩, ⟨hm.mono fun x h => h.1, hn⟩,
    hq.mono fun x h => h.le⟩, fun Φ i1 i2 => ⟨Or.inl a0, ?_⟩⟩
  refine ((i1.const_mul a⁻¹).fun_add i2).congr_deriv ?_
  have b0 := hb.self_of_nhds
  have e2 : 1 + (a ^ 2 * t ^ (2 * p))⁻¹ = 1 + (a * t ^ p)⁻¹ ^ 2 := by
    rw [hm.self_of_nhds.2, inv_pow, mul_pow]
  rw [Real.exp_arsinh, e2, mul_inv]

/-- 7.5.2 #24: `exp (arsinh u) = u + √(1 + u²)`. -/
theorem rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion_holds_real : rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.conditions
    rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.body rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.result
      rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.integrals
  intro env hcs t hF
  simp [rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  obtain ⟨h0, ⟨h1, h2⟩, -⟩ := hF
  have a0 : a ≠ 0 := left_ne_zero_of_mul
    (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  have hb : ∀ᶠ x in 𝓝 t, x ^ p ≠ 0 :=
    h2.mono fun x h => right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  have hm : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined x (2 * p) ∧ x ^ (2 * p) = (x ^ p) ^ 2 := by
    filter_upwards [h1] with x h
    have h' := PowerAlgebraLaws.real.mul_int x p 2 h
    rw [mul_comm 2 p]
    exact ⟨by simpa using h'.1, by simpa [Toolkit.real_pow_eq] using h'.2⟩
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + (a ^ 2 * x ^ (2 * p))⁻¹ := by
    filter_upwards [hm] with x h
    rw [h.2]
    positivity
  have hn : ∀ᶠ x in 𝓝 t, ¬a ^ 2 = 0 ∧ ¬x ^ (2 * p) = 0 ∨ (0 < a ^ 2 * x ^ (2 * p) ∨
      a ^ 2 * x ^ (2 * p) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) := by
    filter_upwards [hm, hb] with x h h'
    refine Or.inl ⟨pow_ne_zero 2 a0, ?_⟩
    rw [h.2]
    exact pow_ne_zero 2 h'
  have hs : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined x (m + -p) ∧
      x ^ (m + -p) = x ^ m * (x ^ p)⁻¹ := by
    filter_upwards [h0, h1] with x h h'
    have i := PowerAlgebraLaws.real.mul_int x p (-1) h'
    have j := PowerAlgebraLaws.real.add x m (p * ((-1 : ℤ) : ℝ)) h i.1
    have ep : p * ((-1 : ℤ) : ℝ) = -p := by
      push_cast
      ring
    rw [ep] at i j
    refine ⟨j.1, ?_⟩
    have j2 := j.2
    rw [i.2] at j2
    simpa [Toolkit.real_pow_eq] using j2
  refine ⟨⟨hs.mono fun x h => h.1, h0, ⟨hm.mono fun x h => h.1, hn⟩,
    hq.mono fun x h => h.le⟩, fun Φ i1 i2 => ⟨Or.inl a0, ?_⟩⟩
  refine ((i1.const_mul a⁻¹).fun_add i2).congr_deriv ?_
  have b0 := hb.self_of_nhds
  have e2 : 1 + (a ^ 2 * t ^ (2 * p))⁻¹ = 1 + (a * t ^ p)⁻¹ ^ 2 := by
    rw [hm.self_of_nhds.2, inv_pow, mul_pow]
  rw [Real.exp_arsinh, e2, hs.self_of_nhds.2, mul_inv]
  ring

/-- 7.5.2 #20: `exp (arcosh u) = u + √(u² - 1)`, to an integer power. -/
theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting_holds_real : rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.conditions
    rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.body rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.result
      rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.integrals
  intro env hcs t hF
  simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_exp_eq, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (FieldInterpretation.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h1
  have u1 : 0 < u := inv_pos.1 (lt_of_lt_of_le one_pos h2)
  have u2 : 0 ≤ 1 + -u := by
    have := (one_le_inv₀ u1).1 h2
    linarith
  have u3 : 0 < 1 + u := by linarith
  have e : u⁻¹ + √((1 + -u) * (1 + u)⁻¹) + u⁻¹ * √((1 + -u) * (1 + u)⁻¹) = Real.exp
    (Real.arcosh u⁻¹) := by
    have e1 : u⁻¹ ^ 2 - 1 = ((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹) := by
      field_simp
      ring
    have e2 : √(((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹)) =
        (1 + u) * u⁻¹ * √((1 + -u) * (1 + u)⁻¹) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [Real.exp_arcosh h2, e1, e2]
    generalize √((1 + -u) * (1 + u)⁻¹) = R
    field_simp
    ring
  simp only [e, Real.rpow_intCast, Toolkit.real_exp_intCast_mul]
  exact ⟨⟨⟨Or.inl u0, Or.inl u3.ne', by positivity⟩, Or.inl (Real.exp_pos _)⟩, fun Φ h => h⟩

/-- 7.5.2 #21: `exp (arsinh u) = u + √(1 + u²)`, to an integer power. -/
theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_real : rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.conditions
    rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.body rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.result
      rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.integrals
  intro env hcs t hF
  simp [rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  obtain ⟨h1, -⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (FieldInterpretation.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h1
  have e : u⁻¹ + √(1 + (u ^ 2)⁻¹) = Real.exp (Real.arsinh u⁻¹) := by
    rw [Real.exp_arsinh, inv_pow]
  simp only [e, Real.rpow_intCast, Toolkit.real_exp_intCast_mul]
  exact ⟨⟨⟨Or.inl u0, Or.inl (pow_ne_zero 2 u0), by positivity⟩, Or.inl (Real.exp_pos _)⟩, fun Φ h
    => h⟩

/-- 7.5.2 #25: `exp (arcosh u) = u + √(u² - 1)`, to an integer power. -/
theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting_holds_real : rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.conditions
    rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.body rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.result
      rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.integrals
  intro env hcs t hF
  simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_exp_eq, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  obtain ⟨h0, ⟨h1, h2⟩⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (FieldInterpretation.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h1
  have u1 : 0 < u := inv_pos.1 (lt_of_lt_of_le one_pos h2)
  have u2 : 0 ≤ 1 + -u := by
    have := (one_le_inv₀ u1).1 h2
    linarith
  have u3 : 0 < 1 + u := by linarith
  have e : u⁻¹ + √((1 + -u) * (1 + u)⁻¹) + u⁻¹ * √((1 + -u) * (1 + u)⁻¹) = Real.exp
    (Real.arcosh u⁻¹) := by
    have e1 : u⁻¹ ^ 2 - 1 = ((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹) := by
      field_simp
      ring
    have e2 : √(((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹)) =
        (1 + u) * u⁻¹ * √((1 + -u) * (1 + u)⁻¹) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [Real.exp_arcosh h2, e1, e2]
    generalize √((1 + -u) * (1 + u)⁻¹) = R
    field_simp
    ring
  simp only [e, Real.rpow_intCast, Toolkit.real_exp_intCast_mul]
  exact ⟨⟨h0, ⟨⟨Or.inl u0, Or.inl u3.ne', by positivity⟩, Or.inl (Real.exp_pos _)⟩⟩, fun Φ h => h⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.5.2 #5: rewriting as the same integral. -/
theorem rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated.conditions
      rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated.body rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated.result
      rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated_holds_real : rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated_holds_complex : rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule005PowerOfLinearInArcsechOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 7.5.2 #6: rewriting as the same integral. -/
theorem rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated.conditions
      rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated.body rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated.result
      rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated_holds_real : rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated_holds_complex : rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule006PowerOfLinearInArccschOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 7.5.2 #13: rewriting as the same integral. -/
theorem rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated.conditions
      rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated.body rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated.result
      rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated_holds_real : rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated_holds_complex : rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule015LinearPowerTimesPowerOfLinearInArcsechOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 7.5.2 #14: rewriting as the same integral. -/
theorem rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated.conditions
      rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated.body rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated.result
      rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated_holds_real : rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated_holds_complex : rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule016LinearPowerTimesPowerOfLinearInArccschOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.x rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.conditions rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.body rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.result
      rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.integrals rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.proportional_linear_of_affine_substitution K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution .real :=
  rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.x rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.conditions rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.body rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.result
      rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.integrals rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.proportional_linear_of_affine_substitution K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution .real :=
  rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.x rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.conditions rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.body rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.result
      rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.integrals rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution .real :=
  rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.x rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.conditions rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.body rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.result
      rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.integrals rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution .real :=
  rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_05_02Rule002ArccschOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule002ArccschOfLinearReduction.conditions rubi07_05_02Rule002ArccschOfLinearReduction.body rubi07_05_02Rule002ArccschOfLinearReduction.result rubi07_05_02Rule002ArccschOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_05_02Rule002ArccschOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_05_02Rule002ArccschOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hr1 : (1 + 1 * ((c + d * x) ^ 2)⁻¹ : 𝕜) = 1 + (c + d * x)⁻¹ ^ 2 := by
    simp only [inv_pow]
    ring
  simp only [hr1]
  have hn1 : (c + d * x) ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_eq_inv (fun h => H3 (by linear_combination h))
      (ic.arcsinh_root _ H4).2 (by ring)
  have hn2 : c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : 1 + (c + d * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + (c + d * x)⁻¹ ^ 2 = ((c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1)) / ((c + d
        * x) ^ 2) by (field_simp; ring)]
    exact div_ne_zero (hn3) (pow_ne_zero _ H3)
  have hn5 : (c + d * x) * I.root (1 + (c + d * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show (c + d * x) * I.root (1 + (c + d * x)⁻¹ ^ 2) 2 = I.root (1 + (c + d * x)⁻¹ ^ 2) 2
        * (c + d * x) by ring]
    exact mul_ne_zero ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (ic.arcsinh_root _ H4).1) hn4)) (H3)
  refine ⟨⟨⟨pow_ne_zero 2 H3, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
      (ic.arcsinh_root _ H4).1)⟩, hn5⟩, ⟨⟨⟨H3, H4⟩, H2⟩, fun _ => FunctionHasDerivativeAt.arcsinh ic H4 rfl⟩, ?_⟩
  have hx1 : I.root (1 + (c + d
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H4).1) hn4)
  generalize I.fn .arcsinh (c + d * x)⁻¹ = X1 at *
  generalize I.root (1 + (c + d * x)⁻¹ ^ 2) 2 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi07_05_02Rule002ArccschOfLinearReduction_holds_real : rubi07_05_02Rule002ArccschOfLinearReduction.HoldsForAllExponents .real := rubi07_05_02Rule002ArccschOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_05_02Rule002ArccschOfLinearReduction_holds_complex : rubi07_05_02Rule002ArccschOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_05_02Rule002ArccschOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
