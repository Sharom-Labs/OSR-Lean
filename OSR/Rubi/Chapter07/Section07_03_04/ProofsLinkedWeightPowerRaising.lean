module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction
public import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_04.LinkedQuadraticDerivatives

@[expose] public section
noncomputable section

/-! # Power-raising recurrences for linked monomial and quadratic weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

omit [CharZero 𝕜] in
private theorem linked_weight_derivative_with_extra_term (K : PowerDerivativeLaws I P) {c d f t m q : 𝕜}
    (hX : P.powDefined (f * t) m) (hB : P.powDefined (linkedBase c d t) q) :
    HasDerivAt (fun x => P.pow (f * x) m * P.pow (linkedBase c d x) (q + 1))
      (f * m * (P.pow (f * t) (m + -1) * P.pow (linkedBase c d t) q) * d -
        f * (m + 2 * q + 2) * c ^ 2 * t ^ 2 * (P.pow (f * t) (m + -1) * P.pow (linkedBase c d t) q) * d) t := by
  have h₁ := K.hasDerivAt_comp_div (f := fun x => f * x) hX ((hasDerivAt_id' t).const_mul f)
  have h₂ := K.hasDerivAt_comp_div (f := linkedBase c d)
    (K.defined_of_eq_add_int 1 hB (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul (-(c ^ 2 * d))).const_add d)
  refine (h₁.fun_mul h₂).congr_deriv ?_
  have hpB := K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hB) (q + 1) q 1 (by push_cast; ring)
  have hpX := K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hX) m (m + -1) 1 (by push_cast; ring)
  rw [hpB, hpX]
  simp only [pow_one, mul_one]
  generalize P.pow (f * t) (m + -1) = A at *
  generalize P.pow (linkedBase c d t) q = B at *
  have hX0 := K.ne_zero _ _ hX
  have ht0 := right_ne_zero_of_mul hX0

  have hB0 := K.ne_zero _ _ hB
  calc
    _ = m * A * f * (B * linkedBase c d t) + A * (f * t) * ((q + 1) * B * (-(c ^ 2 * d) * (2 * t))) := by
      rw [show (2 : ℕ) - 1 = 1 by decide, pow_one]
      push_cast
      field_simp
    _ = _ := by
      unfold linkedBase
      ring

omit [CharZero 𝕜] in
private theorem linked_weight_derivative (K : PowerDerivativeLaws I P) {c d f t m q : 𝕜}
    (hm : m + 2 * q + 2 = 0)
    (hX : P.powDefined (f * t) m) (hB : P.powDefined (linkedBase c d t) q) :
    HasDerivAt (fun x => P.pow (f * x) m * P.pow (linkedBase c d x) (q + 1))
      (f * m * (P.pow (f * t) (m + -1) * P.pow (linkedBase c d t) q) * d) t := by
  simpa only [hm, mul_zero, zero_mul, sub_zero] using linked_weight_derivative_with_extra_term K hX hB

omit [CharZero 𝕜] in
private theorem raising_with_linked_weight (K : PowerDerivativeLaws I P)
    {U Φ : 𝕜 → 𝕜} {c d f t m q p k : 𝕜}
    (hm : m + 2 * q + 2 = 0) (hk : k ≠ 0) (hd : d ≠ 0) (hp : p + 1 ≠ 0)
    (hX : P.powDefined (f * t) m) (hB : P.powDefined (linkedBase c d t) q)
    (hU : P.powDefined (U t) p) (hU' : HasDerivAt U (k * d / linkedBase c d t) t)
    (hΦ : HasDerivAt Φ (P.pow (f * t) (m + -1) * P.pow (linkedBase c d t) q * P.pow (U t) (p + 1)) t) :
    HasDerivAt (fun x =>
      P.pow (f * x) m * P.pow (linkedBase c d x) (q + 1) * P.pow (U x) (p + 1) * (k * d * (p + 1))⁻¹ +
      -(f * m * (k * (p + 1))⁻¹ * Φ x))
      (P.pow (f * t) m * P.pow (linkedBase c d t) q * P.pow (U t) p) t := by
  have hW := linked_weight_derivative K hm hX hB
  have hV := K.hasDerivAt_comp_div
    (K.defined_of_eq_add_int 1 hU (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)) hU'
  refine (((hW.fun_mul hV).mul_const _).fun_add ((hΦ.const_mul _).fun_neg)).congr_deriv ?_
  have hB0 := K.ne_zero _ _ hB
  have hU0 := K.ne_zero _ _ hU
  rw [K.pow_eq_pow_mul_of_eq_add_nat hB0 (q + 1) q 1 (by push_cast; ring),
    K.pow_eq_pow_mul_of_eq_add_nat hU0 (p + 1) p 1 (by push_cast; ring)]
  simp only [pow_one]
  field_simp
  ring

omit [CharZero 𝕜] in
private theorem raising_with_extra_term (K : PowerDerivativeLaws I P)
    {U Φ Ψ : 𝕜 → 𝕜} {b c d t m q p : 𝕜}
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hp : p + 1 ≠ 0)
    (hX : P.powDefined t m) (hB : P.powDefined (linkedBase c d t) q)
    (hU : P.powDefined (U t) p) (hU' : HasDerivAt U (b * c * d / linkedBase c d t) t)
    (hΦ : HasDerivAt Φ (P.pow t (m + -1) * P.pow (linkedBase c d t) q * P.pow (U t) (p + 1)) t)
    (hΨ : HasDerivAt Ψ (P.pow t (m + 1) * P.pow (linkedBase c d t) q * P.pow (U t) (p + 1)) t) :
    HasDerivAt (fun x =>
      P.pow x m * P.pow (linkedBase c d x) (q + 1) * P.pow (U x) (p + 1) * (b * c * d * (p + 1))⁻¹ +
      -(m * (b * c * (p + 1))⁻¹ * Φ x) + c * (m + 2 * q + 2) * (b * (p + 1))⁻¹ * Ψ x)
      (P.pow t m * P.pow (linkedBase c d t) q * P.pow (U t) p) t := by
  have hW := linked_weight_derivative_with_extra_term K (f := 1) (by simpa only [one_mul] using hX) hB
  simp only [one_mul] at hW
  have hV := K.hasDerivAt_comp_div
    (K.defined_of_eq_add_int 1 hU (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)) hU'
  refine ((((hW.fun_mul hV).mul_const _).fun_add ((hΦ.const_mul _).fun_neg)).fun_add
    (hΨ.const_mul _)).congr_deriv ?_
  have hB0 := K.ne_zero _ _ hB
  have hU0 := K.ne_zero _ _ hU
  have hX0 := K.ne_zero _ _ hX
  rw [K.pow_eq_pow_mul_of_eq_add_nat hB0 (q + 1) q 1 (by push_cast; ring),
    K.pow_eq_pow_mul_of_eq_add_nat hU0 (p + 1) p 1 (by push_cast; ring),
    K.pow_eq_pow_mul_of_eq_add_nat hX0 (m + 1) (m + -1) 2 (by push_cast; ring)]
  simp only [pow_one]
  field_simp
  ring

private theorem raising_quadratic_with_linked_weight (K : PowerDerivativeLaws I P)
    {U Φ : 𝕜 → 𝕜} {b c d t q p : 𝕜}
    (hc : c ≠ 0) (hd : d ≠ 0) (hq : q + 1 ≠ 0)
    (hB : P.powDefined (linkedBase c d t) q)
    (hU : P.powDefined (U t) p) (hU' : HasDerivAt U (b * c * d / linkedBase c d t) t)
    (hΦ : HasDerivAt Φ (P.pow (linkedBase c d t) q * P.pow (U t) (p + -1)) t) :
    HasDerivAt (fun x =>
      P.pow (linkedBase c d x) (q + 1) * P.pow (U x) p * (2 * (-(c ^ 2 * d)) * (q + 1))⁻¹ +
      b * p * (2 * c * (q + 1))⁻¹ * Φ x)
      (t * P.pow (linkedBase c d t) q * P.pow (U t) p) t := by
  have hB' := K.hasDerivAt_comp_div (f := linkedBase c d)
    (K.defined_of_eq_add_int 1 hB (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul (-(c ^ 2 * d))).const_add d)
  have hV := K.hasDerivAt_comp_div hU hU'
  refine (((hB'.fun_mul hV).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  have hB0 := K.ne_zero _ _ hB
  have hU0 := K.ne_zero _ _ hU
  rw [K.pow_eq_pow_mul_of_eq_add_nat hB0 (q + 1) q 1 (by push_cast; ring),
    K.pow_eq_pow_mul_of_eq_add_nat hU0 p (p + -1) 1 (by push_cast; ring)]
  simp only [pow_one, show (2 : ℕ) - 1 = 1 by decide, mul_one]
  push_cast
  field_simp
  ring

omit [CharZero 𝕜] in
private theorem raising_monomial_with_linked_weight (K : PowerDerivativeLaws I P)
    {U Φ : 𝕜 → 𝕜} {c d f t m q p k : 𝕜}
    (hm : m + 2 * q + 3 = 0) (hm' : m + 1 ≠ 0) (hd : d ≠ 0)
    (hX : P.powDefined (f * t) m) (hB : P.powDefined (linkedBase c d t) q)
    (hU : P.powDefined (U t) p) (hU' : HasDerivAt U (k * d / linkedBase c d t) t)
    (hΦ : HasDerivAt Φ (P.pow (f * t) (m + 1) * P.pow (linkedBase c d t) q * P.pow (U t) (p + -1)) t) :
    HasDerivAt (fun x =>
      P.pow (f * x) (m + 1) * P.pow (linkedBase c d x) (q + 1) * P.pow (U x) p * (d * f * (m + 1))⁻¹ +
      -(k * p * (f * (m + 1))⁻¹ * Φ x))
      (P.pow (f * t) m * P.pow (linkedBase c d t) q * P.pow (U t) p) t := by
  have hXm := K.defined_of_eq_add_int 1 hX (show m + 1 = m + ↑(1 : ℤ) by push_cast; ring)
  have hW := linked_weight_derivative K (show (m + 1) + 2 * q + 2 = 0 by linear_combination hm) hXm hB
  have hV := K.hasDerivAt_comp_div hU hU'
  rw [show m + 1 + -1 = m by ring] at hW
  refine (((hW.fun_mul hV).mul_const _).fun_add ((hΦ.const_mul _).fun_neg)).congr_deriv ?_
  have hB0 := K.ne_zero _ _ hB
  have hU0 := K.ne_zero _ _ hU
  have hf := left_ne_zero_of_mul (K.ne_zero _ _ hX)
  rw [K.pow_eq_pow_mul_of_eq_add_nat hB0 (q + 1) q 1 (by push_cast; ring),
    K.pow_eq_pow_mul_of_eq_add_nat hU0 p (p + -1) 1 (by push_cast; ring)]
  simp only [pow_one]
  field_simp
  ring

/-- Raise the inverse hyperbolic power using the common linked weight. -/
def rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
    id := "integration.rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor"
    description := "Raise the inverse hyperbolic power with only its nonzero divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor, rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hB⟩, hA, hU⟩ := hF
  obtain ⟨he, hm, hN, hp⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hK := mul_ne_zero hN.1 hN.2
  have hU' := linked_direct_derivative (a := a) (b := b) ic hA.self_of_nhds hB0
  have hm' : m + 2 * q + 2 = 0 := hm
  have hX' := hX.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show m + -1 = m + ↑(-1 : ℤ) by push_cast; ring)
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg] using
    raising_with_linked_weight K hm' hK hd hp hX.self_of_nhds htB hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts : rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Use the same raising recurrence for this source occurrence. -/
def rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor with
    id := "integration.rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor"
    legacyId := rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_real

theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Use the same raising recurrence for this source occurrence. -/
def rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor with
    id := "integration.rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor"
    legacyId := rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.legacyId
    provenance := rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.provenance }

theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_real

theorem rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Raise the inverse hyperbolic power using the common linked weight. -/
def rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor"
    description := "Raise the inverse hyperbolic power with only its nonzero divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
      .ne (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor, rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hB⟩, ⟨hArg, hA⟩, hU⟩ := hF
  obtain ⟨he, hm, hN, hp⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hct : c * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa [not_or, mul_eq_zero] using hArg.self_of_nhds
  have hC := left_ne_zero_of_mul hct
  have hK := mul_ne_zero hN hC
  have hU' := linked_reciprocal_derivative (a := a) (b := b) ic hA.self_of_nhds hct hB0
  have hm' : m + 2 * q + 2 = 0 := hm
  have hX' := hX.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show m + -1 = m + ↑(-1 : ℤ) by push_cast; ring)
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg] using
    raising_with_linked_weight K hm' hK hd hp hX.self_of_nhds htB hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_off_all_cuts : rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Use the same raising recurrence for this source occurrence. -/
def rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor with
    id := "integration.rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor"
    legacyId := rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_real

theorem rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Raise the monomial power instead, retaining the corrected scale factor in the divisor. -/
def rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected with
    id := "integration.rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor"
    description := "Raise the monomial power with its corrected scale and nonzero exponent divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor, rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected, rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hB⟩, hA, hU⟩ := hF
  obtain ⟨he, hm, hmNe⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hU' := linked_direct_derivative (a := a) (b := b) ic hA.self_of_nhds hB0
  have hX' := hX.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show m + 1 = m + ↑(1 : ℤ) by push_cast; ring)
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have hf := left_ne_zero_of_mul (K.ne_zero _ _ hX.self_of_nhds)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg, mul_assoc] using
    raising_monomial_with_linked_weight K hm hmNe hd hX.self_of_nhds htB hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_real : rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_off_all_cuts : rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_complex : rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_off_all_cuts

/-- Use the same monomial recurrence for this source occurrence. -/
def rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor with
    id := "integration.rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroMonomialDivisor"
    legacyId := rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_real : rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_real

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_complex : rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroMonomialDivisor_holds_off_all_cuts

/-- Raise the monomial power instead, retaining the corrected scale factor in the divisor. -/
def rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate with
    id := "integration.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor"
    description := "Raise the monomial power with its corrected scale and nonzero exponent divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor, rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hB⟩, ⟨hArg, hA⟩, hU⟩ := hF
  obtain ⟨he, hm, hmNe⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hct : c * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa [not_or, mul_eq_zero] using hArg.self_of_nhds
  have hU' := linked_reciprocal_derivative (a := a) (b := b) ic hA.self_of_nhds hct hB0
  have hX' := hX.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show m + 1 = m + ↑(1 : ℤ) by push_cast; ring)
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have hf := left_ne_zero_of_mul (K.ne_zero _ _ hX.self_of_nhds)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg, mul_assoc] using
    raising_monomial_with_linked_weight K hm hmNe hd hX.self_of_nhds htB hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_real : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_off_all_cuts : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_complex : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_off_all_cuts

/-- Use the same monomial recurrence for this source occurrence. -/
def rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor with
    id := "integration.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroMonomialDivisor"
    legacyId := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_real : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_real

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_complex : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroMonomialDivisor_holds_off_all_cuts

/-- Raise the inverse hyperbolic power; the extra integral covers an unrestricted monomial order. -/
def rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
    id := "integration.rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor"
    description := "Raise the inverse hyperbolic power with an extra integral and only the nonzero divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor, rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hB⟩, hA, hU⟩ := hF
  obtain ⟨he, hN, hp⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hU' := linked_direct_derivative (a := a) (b := b) ic hA.self_of_nhds hB0
  have hX' := hX.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show m + -1 = m + ↑(-1 : ℤ) by push_cast; ring)
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)
  have hX'' := hX.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show m + 1 = m + ↑(1 : ℤ) by push_cast; ring)
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg] using
    raising_with_extra_term K hN.1 hN.2 hd hp hX.self_of_nhds htB hU.self_of_nhds hU' hΦ hΨ

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Use the same raising recurrence for this source occurrence. -/
def rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor with
    id := "integration.rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor"
    legacyId := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Use the same raising recurrence for this source occurrence. -/
def rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor with
    id := "integration.rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor"
    legacyId := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.legacyId
    provenance := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.provenance }

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Raise the inverse hyperbolic power; the extra integral covers an unrestricted monomial order. -/
def rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor"
    description := "Raise the inverse hyperbolic power with an extra integral and only the nonzero divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor, rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hB⟩, ⟨hArg, hA⟩, hU⟩ := hF
  obtain ⟨he, hN, hp⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hct : c * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa [not_or, mul_eq_zero] using hArg.self_of_nhds
  have hC := left_ne_zero_of_mul hct
  have hU' := linked_reciprocal_derivative (a := a) (b := b) ic hA.self_of_nhds hct hB0
  have hX' := hX.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show m + -1 = m + ↑(-1 : ℤ) by push_cast; ring)
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)
  have hX'' := hX.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show m + 1 = m + ↑(1 : ℤ) by push_cast; ring)
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg] using
    raising_with_extra_term K hN hC hd hp hX.self_of_nhds htB hU.self_of_nhds hU' hΦ hΨ

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_off_all_cuts : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Use the same raising recurrence for this source occurrence. -/
def rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor with
    id := "integration.rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor"
    legacyId := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_real : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_real

theorem rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor_holds_complex : rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroRaisingDivisor_holds_off_all_cuts

/-- Raise the quadratic power while retaining only its nonzero divisors. -/
def rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor : CalculusRule :=
  { rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
    id := "integration.rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor"
    description := "Raise the linked quadratic power with only the nonzero divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor, rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hB, hA, hU⟩ := hF
  obtain ⟨he, hc, hq⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hU' := linked_direct_derivative (a := a) (b := b) ic hA.self_of_nhds hB0
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have he0 : -(c ^ 2 * d) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) hd)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg] using
    raising_quadratic_with_linked_weight K hc hd hq htB hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_real : rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_off_all_cuts : rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_complex : rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_off_all_cuts

/-- Use the same quadratic recurrence for this source occurrence. -/
def rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor : CalculusRule :=
  { rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor with
    id := "integration.rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor"
    legacyId := rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor_holds_real : rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_real

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor_holds_complex : rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroQuadraticDivisor_holds_off_all_cuts

/-- Raise the quadratic power while retaining only its nonzero divisors. -/
def rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor : CalculusRule :=
  { rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor"
    description := "Raise the linked quadratic power with only the nonzero divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hB, ⟨hArg, hA⟩, hU⟩ := hF
  obtain ⟨he, hq⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd : d ≠ 0 := left_ne_zero_of_mul (hlink ▸ hB0)
  have hct : c * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa [not_or, mul_eq_zero] using hArg.self_of_nhds
  have hC := left_ne_zero_of_mul hct
  have hU' := linked_reciprocal_derivative (a := a) (b := b) ic hA.self_of_nhds hct hB0
  have hB' := hB.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x hx =>
    K.defined_of_eq_add_int (-1) hx (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have he0 : -(c ^ 2 * d) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hC) hd)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase, neg_mul, mul_neg] using
    raising_quadratic_with_linked_weight K hC hd hq htB hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_real : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_off_all_cuts : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_complex : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_off_all_cuts

/-- Use the same quadratic recurrence for this source occurrence. -/
def rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor : CalculusRule :=
  { rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor with
    id := "integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor"
    legacyId := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor_holds_real : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_real

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor_holds_complex : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithNonzeroQuadraticDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroQuadraticDivisor_holds_off_all_cuts

omit [CharZero 𝕜] in
private theorem raising_with_pole_split (K : PowerDerivativeLaws I P)
    {U Φ : 𝕜 → 𝕜} {b c d t p : 𝕜}
    (hb : b ≠ 0) (hd : d ≠ 0) (hp : p + 1 ≠ 0) (ht : t ≠ 0)
    (hB : linkedBase c d t ≠ 0) (hL : 1 + c * t ≠ 0)
    (hU : P.powDefined (U t) p) (hU' : HasDerivAt U (b * c * d / linkedBase c d t) t)
    (hΦ : HasDerivAt Φ (P.pow (U t) p * (t * (1 + c * t))⁻¹) t) :
    HasDerivAt (fun x => P.pow (U x) (p + 1) * (b * d * (p + 1))⁻¹ + d⁻¹ * Φ x)
      (P.pow (U t) p * (t * linkedBase c d t)⁻¹) t := by
  have hV := K.hasDerivAt_comp_div
    (K.defined_of_eq_add_int 1 hU (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)) hU'
  refine ((hV.mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  rw [K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hU) (p + 1) p 1 (by push_cast; ring), pow_one]
  have hU0 := K.ne_zero _ _ hU
  field_simp
  unfold linkedBase
  ring

/-- Split the linked rational factor while raising the inverse hyperbolic power. -/
def rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor : CalculusRule :=
  { rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction with
    id := "integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor"
    description := "Split the linked rational factor with only the nonzero power divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor, rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one, one_mul] at *
  obtain ⟨⟨hA, hU⟩, hW⟩ := hF
  obtain ⟨he, hb, hp⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have hlink (x : 𝕜) : linkedBase c d x = d * (1 - c * x) * (1 + c * x) := by unfold linkedBase; ring
  have hWB : ∀ᶠ x in 𝓝 t, x * linkedBase c d x ≠ 0 := hW.mono fun x hx => K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa only [linkedBase, not_or, mul_eq_zero] using hx
  have hB := right_ne_zero_of_mul hWB.self_of_nhds
  have ht := left_ne_zero_of_mul hWB.self_of_nhds
  have hd := left_ne_zero_of_mul (left_ne_zero_of_mul (hlink t ▸ hB))
  have hL := right_ne_zero_of_mul (hlink t ▸ hB)
  have hUL := hWB.mono fun x hx => mul_ne_zero (left_ne_zero_of_mul hx)
    (right_ne_zero_of_mul (hlink x ▸ right_ne_zero_of_mul hx))
  have hU' := linked_direct_derivative (a := a) (b := b) ic hA.self_of_nhds hB
  have hUp := hU.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)
  have hUL' := hUL.mono fun x hx => (Or.inl ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩ :
    (x ≠ 0 ∧ 1 + c * x ≠ 0) ∨ P.powDefined (x * (1 + c * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase] using raising_with_pole_split K hb hd hp ht hB hL hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_real : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_off_all_cuts : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_complex : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_off_all_cuts

/-- Use the same pole split for this source occurrence. -/
def rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor : CalculusRule :=
  { rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor with
    id := "integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor"
    legacyId := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor_holds_real : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_real

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor_holds_complex : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_off_all_cuts

/-- Split the linked rational factor while raising the inverse hyperbolic power. -/
def rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor : CalculusRule :=
  { rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReduction with
    id := "integration.rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor"
    description := "Split the linked rational factor with only the nonzero power divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor, rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one, one_mul] at *
  obtain ⟨⟨⟨hArg, hA⟩, hU⟩, hW⟩ := hF
  obtain ⟨he, hb, hp⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have hlink (x : 𝕜) : linkedBase c d x = d * (1 - c * x) * (1 + c * x) := by unfold linkedBase; ring
  have hWB : ∀ᶠ x in 𝓝 t, x * linkedBase c d x ≠ 0 := hW.mono fun x hx => K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa only [linkedBase, not_or, mul_eq_zero] using hx
  have hB := right_ne_zero_of_mul hWB.self_of_nhds
  have ht := left_ne_zero_of_mul hWB.self_of_nhds
  have hd := left_ne_zero_of_mul (left_ne_zero_of_mul (hlink t ▸ hB))
  have hL := right_ne_zero_of_mul (hlink t ▸ hB)
  have hUL := hWB.mono fun x hx => mul_ne_zero (left_ne_zero_of_mul hx)
    (right_ne_zero_of_mul (hlink x ▸ right_ne_zero_of_mul hx))
  have hct : c * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa [not_or, mul_eq_zero] using hArg.self_of_nhds
  have hU' := linked_reciprocal_derivative (a := a) (b := b) ic hA.self_of_nhds hct hB
  have hUp := hU.mono fun x hx =>
    K.defined_of_eq_add_int 1 hx (show p + 1 = p + ↑(1 : ℤ) by push_cast; ring)
  have hUL' := hUL.mono fun x hx => (Or.inl ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩ :
    (x ≠ 0 ∧ 1 + c * x ≠ 0) ∨ P.powDefined (x * (1 + c * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [linkedBase] using raising_with_pole_split K hb hd hp ht hB hL hU.self_of_nhds hU' hΦ

theorem rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_real : rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_off_all_cuts : rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_complex : rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_off_all_cuts

/-- Use the same pole split for this source occurrence. -/
def rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor : CalculusRule :=
  { rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor with
    id := "integration.rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor"
    legacyId := rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor_holds_real : rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_real

theorem rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor_holds_complex : rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroPowerDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithNonzeroPowerDivisor_holds_off_all_cuts

end OSR.Rubi
