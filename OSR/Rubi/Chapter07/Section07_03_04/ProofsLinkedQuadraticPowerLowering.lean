module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_04.LinkedQuadraticDerivatives

@[expose] public section

/-! # Lowering the quadratic power in linked inverse hyperbolic recurrences -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem lowering_quadratic_with_two_parts (K : PowerDerivativeLaws I P)
    {V W Z Φ Ψ : 𝕜 → 𝕜} {q c d t j k : 𝕜}
    (hc : c ≠ 0) (hq : q ≠ 0) (h2q : 2 * q + 1 ≠ 0)
    (hB : P.powDefined (linkedBase c d t) q)
    (hV : HasDerivAt V (k * c * d / linkedBase c d t * W t) t)
    (hW : HasDerivAt W (j * c * d / linkedBase c d t * Z t) t)
    (hΦ : HasDerivAt Φ (P.pow (linkedBase c d t) (q + -1) * V t) t)
    (hΨ : HasDerivAt Ψ (P.pow (linkedBase c d t) (q + -1) * Z t) t) :
    HasDerivAt (fun x =>
      k * P.pow (linkedBase c d x) q * W x * (2 * c * q * (2 * q + 1))⁻¹ +
      x * P.pow (linkedBase c d x) q * V x * (2 * q + 1)⁻¹ +
      2 * d * q * (2 * q + 1)⁻¹ * Φ x - (k * j * d * (2 * q * (2 * q + 1))⁻¹ * Ψ x))
      (P.pow (linkedBase c d t) q * V t) t := by
  have hB0 := K.ne_zero _ _ hB
  have hB' := K.hasDerivAt_comp_div (f := linkedBase c d) hB
    ((((hasDerivAt_id' t).fun_pow 2).const_mul (-(c ^ 2 * d))).const_add d)
  refine (((((hB'.const_mul k).fun_mul hW).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul hB').fun_mul hV).mul_const _)).fun_add (hΦ.const_mul _)).fun_sub
    (hΨ.const_mul _) |>.congr_deriv ?_
  rw [K.pow_eq_pow_mul_of_eq_add_nat hB0 q (q + -1) 1 (by push_cast; ring), pow_one]
  simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_one]
  push_cast
  generalize hz : 2 * q + 1 = r at *
  field_simp
  unfold linkedBase
  subst r
  ring

omit [CharZero 𝕜] in
private theorem linked_power_lowering_derivative (K : PowerDerivativeLaws I P)
    {U : 𝕜 → 𝕜} {p b c d t : 𝕜} (hU : P.powDefined (U t) p)
    (hU' : HasDerivAt U (b * c * d / linkedBase c d t) t) :
    HasDerivAt (fun x => P.pow (U x) p)
      (b * p * c * d / linkedBase c d t * P.pow (U t) (p + -1)) t := by
  refine (K.hasDerivAt_comp_div hU hU').congr_deriv ?_
  have h0 := K.ne_zero _ _ hU
  rw [K.pow_eq_pow_mul_of_eq_add_nat h0 p (p + -1) 1 (by push_cast; ring), pow_one]
  field_simp

/-- Lower the linked quadratic power with only the nonzero divisors. -/
def rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors : CalculusRule :=
  { rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction with
    id := "integration.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors"
    description := "Lower the linked quadratic power with only the nonzero divisors"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction, Toolkit.productExpression, Toolkit.sumExpression,
    powerExpression, Section07_03_04.hyperbolicArctangentExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hB, hA⟩ := hF
  obtain ⟨he, hc, hq, h2q⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  let U (x : 𝕜) := a + b * I.fn .arctanh (c * x)
  have hU' := linked_direct_derivative (a := a) (b := b) ic hA.self_of_nhds hB0
  have hB' := hB.mono fun x h => K.defined_of_eq_add_int (-1) h (show q + -1 = q + ↑(-1 : ℤ) by push_cast; ring)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hV : HasDerivAt U (b * c * d / linkedBase c d t * (fun _ : 𝕜 => (1 : 𝕜)) t) t := by
    simpa only [mul_one] using hU'
  have hW : HasDerivAt (fun _ : 𝕜 => (1 : 𝕜)) (0 * c * d / linkedBase c d t * (fun _ : 𝕜 => (0 : 𝕜)) t) t := by
    simpa only [mul_zero] using hasDerivAt_const t (1 : 𝕜)
  have hΨ : HasDerivAt (fun _ : 𝕜 => (0 : 𝕜)) (P.pow (linkedBase c d t) (q + -1) * (fun _ : 𝕜 => (0 : 𝕜)) t) t := by
    simpa only [mul_zero] using hasDerivAt_const t (0 : 𝕜)
  simpa only [linkedBase, mul_one, mul_zero, zero_mul, sub_zero] using
    lowering_quadratic_with_two_parts K (V := U) (W := fun _ => 1) (Z := fun _ => 0)
      (Φ := Φ "I1") (Ψ := fun _ => 0) (j := 0) (k := b) hc hq h2q htB hV hW
      (by simpa only [linkedBase] using hΦ) hΨ

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_real : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .real :=
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_off_all_cuts : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_complex : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_off_all_cuts

/-- Use the same lowering recurrence for this source occurrence. -/
def rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors : CalculusRule :=
  { rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors with
    id := "integration.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors"
    legacyId := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors_holds_real : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors.HoldsForAllExponents .real :=
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_real

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors_holds_complex : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_off_all_cuts

/-- Lower the linked quadratic power with only the nonzero divisors. -/
def rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors : CalculusRule :=
  { rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors"
    description := "Lower the linked quadratic power with only the nonzero divisors"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors, rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression, Toolkit.sumExpression,
    powerExpression, Section07_03_04.hyperbolicArctangentExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hB, ⟨hArg, hA⟩⟩ := hF
  obtain ⟨he, hq, h2q⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hct : c * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa only [mul_eq_zero, not_or] using hArg.self_of_nhds
  have hc := left_ne_zero_of_mul hct
  let U (x : 𝕜) := a + b * I.fn .arctanh (c * x)⁻¹
  have hU' := linked_reciprocal_derivative (a := a) (b := b) ic hA.self_of_nhds hct hB0
  have hB' := hB.mono fun x h => K.defined_of_eq_add_int (-1) h (show q + -1 = q + ↑(-1 : ℤ) by push_cast; ring)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hV : HasDerivAt U (b * c * d / linkedBase c d t * (fun _ : 𝕜 => (1 : 𝕜)) t) t := by
    simpa only [mul_one] using hU'
  have hW : HasDerivAt (fun _ : 𝕜 => (1 : 𝕜)) (0 * c * d / linkedBase c d t * (fun _ : 𝕜 => (0 : 𝕜)) t) t := by
    simpa only [mul_zero] using hasDerivAt_const t (1 : 𝕜)
  have hΨ : HasDerivAt (fun _ : 𝕜 => (0 : 𝕜)) (P.pow (linkedBase c d t) (q + -1) * (fun _ : 𝕜 => (0 : 𝕜)) t) t := by
    simpa only [mul_zero] using hasDerivAt_const t (0 : 𝕜)
  simpa only [linkedBase, mul_one, mul_zero, zero_mul, sub_zero] using
    lowering_quadratic_with_two_parts K (V := U) (W := fun _ => 1) (Z := fun _ => 0)
      (Φ := Φ "I1") (Ψ := fun _ => 0) (j := 0) (k := b) hc hq h2q htB hV hW
      (by simpa only [linkedBase] using hΦ) hΨ

theorem rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors_holds_real : rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .real :=
  rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors_holds_complex : rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Lower the linked quadratic power with only the nonzero divisors. -/
def rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors : CalculusRule :=
  { rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
    id := "integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors"
    description := "Lower the linked quadratic power with only the nonzero divisors"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, Toolkit.productExpression, Toolkit.sumExpression,
    powerExpression, Section07_03_04.hyperbolicArctangentExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hB, ⟨hA, hU⟩⟩ := hF
  obtain ⟨he, hc, hq, h2q⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  let U (x : 𝕜) := a + b * I.fn .arctanh (c * x)
  have hU' := linked_direct_derivative (a := a) (b := b) ic hA.self_of_nhds hB0
  have hB' := hB.mono fun x h => K.defined_of_eq_add_int (-1) h (show q + -1 = q + ↑(-1 : ℤ) by push_cast; ring)
  have hU1 := hU.mono fun x h => K.defined_of_eq_add_int (-1) h (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have hU2 := hU.mono fun x h => K.defined_of_eq_add_int (-2) h (show p + -2 = p + ↑(-2 : ℤ) by push_cast; ring)
  have hV := linked_power_lowering_derivative K (t := t) (c := c) (d := d) hU.self_of_nhds hU'
  have hW := linked_power_lowering_derivative K (t := t) (c := c) (d := d) hU1.self_of_nhds hU'
  rw [show p + -1 + -1 = p + -2 by ring] at hW
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨by tauto, ?_⟩⟩
  have h := lowering_quadratic_with_two_parts K (V := fun x => P.pow (U x) p)
    (W := fun x => P.pow (U x) (p + -1)) (Z := fun x => P.pow (U x) (p + -2))
    (Φ := Φ "I1") (Ψ := Φ "I2") hc hq h2q htB hV hW
    (by simpa only [linkedBase] using hΦ) (by simpa only [linkedBase] using hΨ)
  have hcoef : b * p * (b * (p + -1)) * d = b ^ 2 * d * p * (p + -1) := by ring
  simpa only [linkedBase, hcoef, sub_eq_add_neg, neg_mul, mul_neg, neg_add_rev] using h

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_real : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .real :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_off_all_cuts : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_complex : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_off_all_cuts

/-- Use the same lowering recurrence for this source occurrence. -/
def rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors : CalculusRule :=
  { rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors with
    id := "integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors"
    legacyId := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.legacyId
    provenance := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.provenance }

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors_holds_real : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors.HoldsForAllExponents .real :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_real

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors_holds_complex : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithNonzeroLoweringDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_off_all_cuts

/-- Use the same lowering recurrence for this source occurrence. -/
def rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroLoweringDivisors : CalculusRule :=
  { rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors with
    id := "integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroLoweringDivisors"
    legacyId := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.legacyId
    provenance := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.provenance }

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroLoweringDivisors_holds_real : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroLoweringDivisors.HoldsForAllExponents .real :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_real

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroLoweringDivisors_holds_complex : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithNonzeroLoweringDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithNonzeroLoweringDivisors_holds_off_all_cuts

/-- Lower the linked quadratic power with only the nonzero divisors. -/
def rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors : CalculusRule :=
  { rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors"
    description := "Lower the linked quadratic power with only the nonzero divisors"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors, rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, Toolkit.productExpression, Toolkit.sumExpression,
    powerExpression, Section07_03_04.hyperbolicArctangentExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hB, ⟨⟨hArg, hA⟩, hU⟩⟩ := hF
  obtain ⟨he, hq, h2q⟩ := hcs
  have he' : e = -(c ^ 2 * d) := by linear_combination he
  subst e
  have htB : P.powDefined (linkedBase c d t) q := hB.self_of_nhds
  have hB0 := K.ne_zero _ _ htB
  have hct : c * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one <| by
    simpa only [mul_eq_zero, not_or] using hArg.self_of_nhds
  have hc := left_ne_zero_of_mul hct
  let U (x : 𝕜) := a + b * I.fn .arctanh (c * x)⁻¹
  have hU' := linked_reciprocal_derivative (a := a) (b := b) ic hA.self_of_nhds hct hB0
  have hB' := hB.mono fun x h => K.defined_of_eq_add_int (-1) h (show q + -1 = q + ↑(-1 : ℤ) by push_cast; ring)
  have hU1 := hU.mono fun x h => K.defined_of_eq_add_int (-1) h (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have hU2 := hU.mono fun x h => K.defined_of_eq_add_int (-2) h (show p + -2 = p + ↑(-2 : ℤ) by push_cast; ring)
  have hV := linked_power_lowering_derivative K (t := t) (c := c) (d := d) hU.self_of_nhds hU'
  have hW := linked_power_lowering_derivative K (t := t) (c := c) (d := d) hU1.self_of_nhds hU'
  rw [show p + -1 + -1 = p + -2 by ring] at hW
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨by tauto, ?_⟩⟩
  have h := lowering_quadratic_with_two_parts K (V := fun x => P.pow (U x) p)
    (W := fun x => P.pow (U x) (p + -1)) (Z := fun x => P.pow (U x) (p + -2))
    (Φ := Φ "I1") (Ψ := Φ "I2") hc hq h2q htB hV hW
    (by simpa only [linkedBase] using hΦ) (by simpa only [linkedBase] using hΨ)
  have hcoef : b * p * (b * (p + -1)) * d = b ^ 2 * d * p * (p + -1) := by ring
  simpa only [linkedBase, hcoef, sub_eq_add_neg, neg_mul, mul_neg, neg_add_rev] using h

theorem rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors_holds_real : rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .real :=
  rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors_holds_complex : rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithNonzeroLoweringDivisors_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
