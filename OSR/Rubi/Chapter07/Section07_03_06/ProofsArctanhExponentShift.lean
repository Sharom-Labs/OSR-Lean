module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules007To088WithFunctionFactor
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: absorb any integral half-exponent into the linked binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem linked_arctanh_power_shift [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P)
    {B c z p : 𝕜} (k : ℤ) (hB : P.powDefined B p) (hz : I.fnDefined .arctanh z)
    (hBz : B = c * ((1 + z) * (1 + -z))) :
    P.powDefined B (p - k) ∧ P.powDefined B (p + k) ∧
    P.powDefined c k ∧ P.pow c k ≠ 0 ∧
    P.powDefined (1 + z) (2 * k) ∧ P.powDefined (1 + -z) (2 * k) ∧ P.pow (1 + -z) (2 * k) ≠ 0 ∧
    P.pow B p * I.exp (2 * k * I.fn .arctanh z) = P.pow c k * (P.pow B (p - k) * P.pow (1 + z) (2 * k)) ∧
    P.pow B p * I.exp (2 * k * I.fn .arctanh z) = (P.pow c k)⁻¹ * (P.pow B (p + k) * (P.pow (1 + -z) (2 * k))⁻¹) := by
  obtain ⟨hl, hr, he⟩ := L.exp_arctanh k hz
  have hc : c ≠ 0 := fun hc => L.pow.ne_zero _ _ hB (by rw [hBz, hc, zero_mul])
  have up := L.shift (e := p + k) 1 k hB rfl (by push_cast; ring) rfl
  have dn := L.shift (e := p - k) 1 (-k) hB rfl (by push_cast; ring) rfl
  have pc := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hc rfl rfl
  have pl := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) hl (by push_cast; ring) rfl
  have pr := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) hr (by push_cast; ring) rfl
  refine ⟨dn.1, up.1, pc.1, L.pow_ne pc.1, pl.1, pr.1, L.pow_ne pr.1, ?_, ?_⟩
  · rw [he, pc.2, dn.2, pl.2, zpow_neg, hBz, mul_zpow, mul_zpow, mul_zpow, inv_zpow,
      zpow_add₀ hl, zpow_one]
    have := zpow_ne_zero k hc
    have := zpow_ne_zero k hl
    have := zpow_ne_zero k hr
    field_simp
  · rw [he, pc.2, up.2, pr.2, hBz, mul_zpow, mul_zpow, mul_zpow, inv_zpow,
      zpow_add₀ hr, zpow_one]
    have := zpow_ne_zero k hc
    have := zpow_ne_zero k hr
    field_simp

/-- Split the exponential into its two principal affine powers, leaving the existing weight unchanged. -/
def rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests : CalculusRule :=
  { rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients with
    id := "integration.rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests"
    description := "Split the exponential into its two principal affine powers, leaving the existing weight unchanged"
    conditions := [] }

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests.conditions rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests.body rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests.result rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests, rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_mul_arctanh n h2
  rw [show -1 * a * x = -(a * x) by ring, h3]
  exact ⟨⟨⟨h1, d1⟩, d2, d3⟩, by ring⟩

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_real : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests.HoldsForAllExponents .real := rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_off_all_cuts : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests.HoldsOffAllCuts .complex := rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_complex : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_off_all_cuts

/-- Shift the linked quadratic power by either sign of the integral half-exponent. -/
def rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent : CalculusRule :=
  { rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients with
    id := "integration.rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent"
    description := "Shift the linked quadratic power by either sign of the integral half-exponent"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] }

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.conditions rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.body rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.result rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent, rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, k, hk⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have h := linked_arctanh_power_shift L k h1 h2 h6
  rw [show 2 * (k : 𝕜) * 2⁻¹ = k by ring]
  obtain ⟨hd, hu, hc, hc0, hp, hm, hm0, he, hf⟩ := h
  rw [show p + -1 * (2 * (k : 𝕜)) * 2⁻¹ = p - k by ring]
  refine ⟨⟨hd, hp⟩, hc, ?_⟩
  exact he.symm


theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_real : rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .real := rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_complex : rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.complex

/-- Shift the linked quadratic power by either sign of the integral half-exponent. -/
def rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent : CalculusRule :=
  { rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients with
    id := "integration.rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent"
    description := "Shift the linked quadratic power by either sign of the integral half-exponent"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] }

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.conditions rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.body rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.result rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent, rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, k, hk⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have h := linked_arctanh_power_shift L k h1 h2 h6
  rw [show 2 * (k : 𝕜) * 2⁻¹ = k by ring]
  rw [show -1 * a * x = -(a * x) by ring]
  obtain ⟨hd, hu, hc, hc0, hp, hm, hm0, he, hf⟩ := h
  refine ⟨⟨hu, hm, hm0⟩, ⟨hc, hc0⟩, ?_⟩
  simpa only [one_mul] using hf.symm


theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_real : rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .real := rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_complex : rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.complex

/-- Shift the linked quadratic power by either sign of the integral half-exponent. -/
def rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent : CalculusRule :=
  { rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients with
    id := "integration.rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent"
    description := "Shift the linked quadratic power by either sign of the integral half-exponent"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] }

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.conditions rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.body rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.result rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent, rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, k, hk⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have h := linked_arctanh_power_shift L k h1 h2 h6
  rw [show 2 * (k : 𝕜) * 2⁻¹ = k by ring]
  obtain ⟨hd, hu, hc, hc0, hp, hm, hm0, he, hf⟩ := h
  rw [show p + -1 * (2 * (k : 𝕜)) * 2⁻¹ = p - k by ring]
  refine ⟨⟨⟨h0, hd⟩, hp⟩, hc, ?_⟩
  linear_combination -P.pow x m * he


theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_real : rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .real := rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_complex : rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.complex

/-- Shift the linked quadratic power by either sign of the integral half-exponent. -/
def rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent : CalculusRule :=
  { rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients with
    id := "integration.rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent"
    description := "Shift the linked quadratic power by either sign of the integral half-exponent"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] }

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.conditions rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.body rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.result rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent, rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, k, hk⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have h := linked_arctanh_power_shift L k h1 h2 h6
  rw [show 2 * (k : 𝕜) * 2⁻¹ = k by ring]
  rw [show -1 * a * x = -(a * x) by ring]
  obtain ⟨hd, hu, hc, hc0, hp, hm, hm0, he, hf⟩ := h
  refine ⟨⟨⟨h0, hu⟩, hm, hm0⟩, ⟨hc, hc0⟩, ?_⟩
  linear_combination -P.pow x m * hf


theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_real : rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .real := rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_complex : rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtAnyIntegralHalfExponent_holds_of_laws InverseFunctionLawsNearPoint.complex

/-- The affine-power split also works with any defined function as its weight. -/
def rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor : CalculusRule :=
  { rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor with
    id := "integration.rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor"
    description := "Split the exponential while keeping an arbitrary function weight"
    conditions := [] }

def rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor.heads : List HeadSemantics := []

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor.heads rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_real.off_all_cuts_real)

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor.heads rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTestsFunctionFactor
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithoutCoefficientTests_holds_off_all_cuts)

private theorem linked_arctanh_affine_shift [CharZero 𝕜] [PowerOfConjugatesLaw I P] (L : InverseFunctionLawsNearPoint I P)
    {B c z p : 𝕜} (j : ℤ) (hB : P.powDefined B p) (hz : I.fnDefined .arctanh z)
    (hBz : B = c * (1 + -z)) :
    P.powDefined B (p + -1 * (j : 𝕜)) ∧ P.powDefined (1 + -z ^ 2) ((j : 𝕜) * 2⁻¹) ∧
    P.powDefined c j ∧
    P.pow c j * (P.pow B (p + -1 * (j : 𝕜)) * P.pow (1 + -z ^ 2) ((j : 𝕜) * 2⁻¹)) =
      P.pow B p * I.exp (j * I.fn .arctanh z) := by
  have hv := L.pow.ne_zero _ _ hB
  have hc0 : c ≠ 0 := fun h => hv (by rw [hBz, h, zero_mul])
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_mul_arctanh (j : 𝕜) hz
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + z) (1 + -z) 1 1 ((j : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h15 : 1 + -z ≠ 0 := fun h => hv (by rw [hBz, h, mul_zero])
  have p1 := L.shift (e := p + -1 * (j : 𝕜)) 1 (-j) hB rfl
    (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j hc0 rfl rfl
  have p3 := L.shift (e := (j : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -z ^ 2 = (1 + z) * (1 + -z) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨p1.1, h13, p2.1, ?_⟩
  have h17 : (B) ^ (-j) =
      (c ^ j)⁻¹ * (P.pow (1 + -z) ((j : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [hBz, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ j ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

/-- Absorb any integral slope of the inverse hyperbolic exponential. -/
def rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent : CalculusRule :=
  { rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent"
    description := "Absorb any integral slope of the inverse hyperbolic exponential"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
      .int (.var "n")] }

theorem rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_of_laws [CharZero 𝕜] [PowerOfConjugatesLaw I P] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent.conditions rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent.body rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent.result rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent, rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, j, rfl⟩ := hc
  obtain ⟨h2, h3⟩ := hF
  have hBz : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  obtain ⟨hs, hz, hc, he⟩ := linked_arctanh_affine_shift L j h2 h3 hBz
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = 1 + -(a * x) ^ 2 by ring]
  refine ⟨⟨hs, hz⟩, hc, ?_⟩
  exact he

theorem rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_real : rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent.HoldsForAllExponents .real := rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_complex : rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_of_laws InverseFunctionLawsNearPoint.complex

/-- Absorb any integral slope of the inverse hyperbolic exponential. -/
def rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent : CalculusRule :=
  { rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent"
    description := "Absorb any integral slope of the inverse hyperbolic exponential"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
      .int (.var "n")] }

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_of_laws [CharZero 𝕜] [PowerOfConjugatesLaw I P] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.conditions rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.body rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.result rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent, rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a at *
  obtain ⟨hq, j, rfl⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hBz : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  obtain ⟨hs, hz, hc, he⟩ := linked_arctanh_affine_shift L j h2 h3 hBz
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = 1 + -(a * x) ^ 2 by ring]
  refine ⟨⟨⟨h1, hs⟩, hz⟩, hc, ?_⟩
  linear_combination P.pow (e + f * x) m * he

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_real : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.HoldsForAllExponents .real := rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_off_all_cuts : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.HoldsOffAllCuts .complex := rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_complex : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_off_all_cuts

/-- Normalize the affine weight and split the exponential independently. -/
def rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions : CalculusRule :=
  { rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions"
    description := "Normalize the affine weight and split the exponential independently"
    conditions := [.or (.int (.var "p")) (.gt (.var "c") (.int 0)), .ne (.var "c") (.int 0)] }

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.conditions rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.body rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.result rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions, rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hc0, H2⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_mul_arctanh n h2
  rw [show c + d * x = c * (1 + d * x * c⁻¹) by field_simp] at h1 ⊢
  obtain ⟨e1, e2, e3⟩ := L.scale c _ p hc0 h1
  rw [show -1 * a * x = -(a * x) by ring, h3, e3]
  exact ⟨⟨⟨⟨H2, e2⟩, d1⟩, d2, d3⟩, e1, by ring⟩

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_real : rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.HoldsForAllExponents .real := rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_off_all_cuts : rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.HoldsOffAllCuts .complex := rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_complex : rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_off_all_cuts

/-- Normalize the affine weight and split the exponential with an arbitrary function factor. -/
def rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor : CalculusRule :=
  { rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor with
    id := "integration.rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor"
    description := "Normalize the affine weight independently while keeping an arbitrary function factor"
    conditions := rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions.conditions }

def rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor.heads : List HeadSemantics := []

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor.heads
    rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_real.off_all_cuts_real)

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor.heads
    rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditionsFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingWithOnlyScaleConditions_holds_off_all_cuts)

/-- The earlier copy of the affine shift also needs only the link and an integral exponent. -/
def rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03AtAnyIntegralExponent : CalculusRule :=
  { rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03 with
    id := "integration.rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03AtAnyIntegralExponent"
    description := "Absorb any integral slope of the inverse hyperbolic exponential"
    conditions := rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent.conditions }

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03AtAnyIntegralExponent_holds_real : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03AtAnyIntegralExponent.HoldsForAllExponents .real :=
  rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_real

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03AtAnyIntegralExponent_holds_complex : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03AtAnyIntegralExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingAtAnyIntegralExponent_holds_off_all_cuts

end OSR.Rubi
