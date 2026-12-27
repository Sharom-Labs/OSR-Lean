module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: `(e + f x)^m cosh(c + d x) / (a + b sinh(c + d x))` as two integrals

With `E = e^(c + d x)` and `r² = a² + b²`,
`cosh / (a + b sinh) = -1/b + E / (a - r + b E) + E / (a + r + b E)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Partial fractions in `E`: `s = (E - E⁻¹)/2`, `k = (E + E⁻¹)/2`, and `σ = 1`; or `s` and `k` exchanged and
`σ = -1`. -/
theorem Section06_07_09.hyperbolic_partial_fractions_in_exp [CharZero 𝕜] {a b r E s k σ : 𝕜} (hb : b ≠ 0) (hE : E ≠ 0) (hr : r ^ 2 = a ^ 2 + σ * b ^ 2)
    (hs : s = (E - σ * E⁻¹) * 2⁻¹) (hk : k = (E + σ * E⁻¹) * 2⁻¹) (h : a + b * s ≠ 0) :
    a + -r + b * E ≠ 0 ∧ a + r + b * E ≠ 0 ∧
      k * (a + b * s)⁻¹ = -b⁻¹ + E * (a + -r + b * E)⁻¹ + E * (a + r + b * E)⁻¹ := by
  have e : (a + -r + b * E) * (a + r + b * E) = 2 * b * E * (a + b * s) := by
    rw [hs]
    field_simp
    linear_combination -hr
  have h0 : (a + -r + b * E) * (a + r + b * E) ≠ 0 :=
    e ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hE) h
  have h1 := left_ne_zero_of_mul h0
  have h2 := right_ne_zero_of_mul h0
  refine ⟨h1, h2, ?_⟩
  have h3 : k * (a + b * s)⁻¹ = 2 * b * E * k * ((a + -r + b * E) * (a + r + b * E))⁻¹ := by
    rw [e]
    field_simp
  rw [h3, hk]
  field_simp
  linear_combination -hr

theorem rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.conditions rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.body rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.result rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, fc.sinh_def, fc.cosh_def, K.pow_neg_one,
    K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨⟨hrd, hr⟩, hm, hf, hb⟩ := hcs
  generalize I.ext.fn "r" [a, b] = r at *
  have hm' : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have H := hF.2.mono fun v hv => Section06_07_09.hyperbolic_partial_fractions_in_exp (r := r) (σ := 1) hb (fc.exp_ne (c + d * v))
    (by linear_combination hr) (s := I.fn .sinh (c + d * v)) (k := I.fn .cosh (c + d * v))
    (by rw [fc.sinh_exp]; ring) (by rw [fc.cosh_exp]; ring) (hv.elim id (K.ne_zero _ _))
  refine ⟨⟨⟨hF.1, hrd, H.mono fun v h => .inl h.1⟩, hF.1, hrd, H.mono fun v h => .inl h.2.1⟩,
    fun Φ h1 h2 => ⟨⟨hF.1.mono fun v h => K.defined_of_eq_add_int 1 h (by push_cast; ring), .inl ⟨⟨hb, hf⟩, hm'⟩⟩, ?_⟩⟩
  have hp := hF.1.self_of_nhds
  have h0 := K.ne_zero _ _ hp
  have h3 := K.hasDerivAt_affine_pow_div (K.defined_of_eq_add_int 1 hp (q := m + 1) (by push_cast; ring))
  refine (((h3.mul_const _).fun_neg.fun_add h1).fun_add h2).congr_deriv ?_
  rw [mul_assoc (P.pow (e + f * t) m) (I.fn _ _), H.self_of_nhds.2.2, K.pow_eq_pow_mul_zpow 1 h0 (p := m) (q := m + 1)
    (by push_cast; ring), zpow_one]
  generalize (a + -r + b * I.exp (c + d * t))⁻¹ = X
  generalize (a + r + b * I.exp (c + d * t))⁻¹ = Y
  field_simp

theorem rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.heads rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.heads], fun E _ => rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction_holds_of_laws (.realWithHeads E) (.realWithHeads E)⟩

theorem rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.heads rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction.heads], fun E _ => rubi06_07_09Rule005LinearPowerTimesCoshOverLinearInSinhReduction_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.conditions rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.body rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.result rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, fc.sinh_def, fc.cosh_def, K.pow_neg_one,
    K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨⟨hrd, hr⟩, hm, hf, hb⟩ := hcs
  generalize I.ext.fn "r" [a, b] = r at *
  have hm' : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have H := hF.2.mono fun v hv => Section06_07_09.hyperbolic_partial_fractions_in_exp (r := r) (σ := -1) hb (fc.exp_ne (c + d * v))
    (by linear_combination hr) (s := I.fn .cosh (c + d * v)) (k := I.fn .sinh (c + d * v))
    (by rw [fc.cosh_exp]; ring) (by rw [fc.sinh_exp]; ring) (hv.elim id (K.ne_zero _ _))
  refine ⟨⟨⟨hF.1, hrd, H.mono fun v h => .inl h.1⟩, hF.1, hrd, H.mono fun v h => .inl h.2.1⟩,
    fun Φ h1 h2 => ⟨⟨hF.1.mono fun v h => K.defined_of_eq_add_int 1 h (by push_cast; ring), .inl ⟨⟨hb, hf⟩, hm'⟩⟩, ?_⟩⟩
  have hp := hF.1.self_of_nhds
  have h0 := K.ne_zero _ _ hp
  have h3 := K.hasDerivAt_affine_pow_div (K.defined_of_eq_add_int 1 hp (q := m + 1) (by push_cast; ring))
  refine (((h3.mul_const _).fun_neg.fun_add h1).fun_add h2).congr_deriv ?_
  rw [mul_assoc (P.pow (e + f * t) m) (I.fn _ _), H.self_of_nhds.2.2, K.pow_eq_pow_mul_zpow 1 h0 (p := m) (q := m + 1)
    (by push_cast; ring), zpow_one]
  generalize (a + -r + b * I.exp (c + d * t))⁻¹ = X
  generalize (a + r + b * I.exp (c + d * t))⁻¹ = Y
  field_simp

theorem rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.heads rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.heads], fun E _ => rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction_holds_of_laws (.realWithHeads E) (.realWithHeads E)⟩

theorem rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.heads rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction.heads], fun E _ => rubi06_07_09Rule006LinearPowerTimesSinhOverLinearInCoshReduction_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi
