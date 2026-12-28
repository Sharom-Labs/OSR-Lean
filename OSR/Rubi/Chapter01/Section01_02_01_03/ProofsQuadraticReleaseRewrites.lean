module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions
import OSR.Toolkit.WeightedRecurrence


public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic

@[expose] public section
noncomputable section

/-! # Moving powers between quadratic factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI release #29: only the coefficient balance and domain requirements remain. -/
def rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct : CalculusRule := { rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:29"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int 0),
    .eq (.var "m") (.var "p"),
    .int (.var "p")] }

theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct.conditions rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct.body rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct.result rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct, rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, rfl, ⟨k, rfl⟩⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h1
  have h5 := L.pow.ne_zero _ _ h3
  have e1 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by
    linear_combination -x * hq1 - x ^ 2 * hq2
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  rw [p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h2, p3.1⟩, by ring⟩


theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct_holds_complex : rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProduct_holds_of_laws InterpretationLawsNearPoint.complex

/-- RUBI release #29: only the coefficient balance and domain requirements remain. -/
def rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal : CalculusRule := { rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:29"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int 0),
    .eq (.var "m") (.var "p")] }

theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal_holds_real :
    rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal.HoldsForAllExponents .real := by
  let L := InterpretationLawsNearPoint.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal, rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, rfl⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h1
  have h5 := L.pow.ne_zero _ _ h3
  have e1 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by
    linear_combination -x * hq1 - x ^ 2 * hq2
  rw [e1]
  by_cases hp : ∃ k : ℤ, m = k
  · obtain ⟨k, rfl⟩ := hp
    have p1 := L.pow_eq_of_zpow_eq (e := (k : ℝ)) k h4 rfl rfl
    have p2 := L.pow_eq_of_zpow_eq (e := (k : ℝ)) k h5 rfl rfl
    have p3 := L.pow_eq_of_zpow_eq (e := (k : ℝ)) k (mul_ne_zero h4 h5) rfl rfl
    rw [p1.2, p2.2, p3.2, mul_zpow]
    exact ⟨⟨h2, p3.1⟩, by ring⟩
  · have hL : 0 < d + e * x := by simpa only [PowerExtension.real, hp, and_false, or_false] using h1
    have hQ : 0 < a + b * x + c * x ^ 2 := by
      simpa only [PowerExtension.real, hp, and_false, or_false] using h3
    refine ⟨⟨h2, Or.inl (mul_pos hL hQ)⟩, ?_⟩
    change (f + g * x) ^ n * ((d + e * x) * (a + b * x + c * x ^ 2)) ^ m = _
    rw [Real.mul_rpow hL.le hQ.le]
    simp only [PowerExtension.real]
    ring


/-- RUBI release #36: only the coefficient balance and domain requirements remain. -/
def rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand : CalculusRule := { rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:36"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
    .int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.ne (.var "a") (.int 0)) (.or (.ne (.var "b") (.int 0)) (.ne (.var "c") (.int 0)))] }

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand.conditions rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand.body rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand.result
      rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand, rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, hd, he, hPoly⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hv := L.pow.ne_zero _ _ H1
  have hf : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination (-x) * hq
  have hl : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h
    by_cases hD : b ^ 2 - 4 * a * c = 0
    · have hc0 : c ≠ 0 := by
        intro hc0
        have hb0 : b = 0 := by
          apply pow_eq_zero_iff two_ne_zero |>.1
          simpa [hc0] using hD
        have ha0 : a = 0 := by
          apply (mul_eq_zero.mp (show a * e ^ 2 = 0 by simpa [hc0, hb0] using hq)).resolve_right
          exact pow_ne_zero _ he
        simpa [ha0, hb0, hc0] using hPoly
      have h1 : (c * d ^ 2 - a * e ^ 2) ^ 2 = 0 := by
        linear_combination d ^ 2 * e ^ 2 * hD + (c * d ^ 2 + a * e ^ 2 + b * d * e) * hq
      have h2 : c * d ^ 2 - a * e ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
      have h3 : a * e + c * x * d = 0 := by
        field_simp at h
        linear_combination h
      exact mul_ne_zero (mul_ne_zero hc0 hd) hv (by linear_combination h2 + e * h3)
    · exact E.quadratic a b c x (hN.mono fun v hv => hv.2) hD (by rw [hf, h, mul_zero])
  have hQ : a + b * x + c * x ^ 2 ≠ 0 := hf ▸ mul_ne_zero hv hl
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k : 𝕜)) (r := (d + e * x) ^ k) k hv
    (by push_cast; ring) rfl
  have hp2 := L.pow_eq_of_zpow_eq (v := a * d⁻¹ + c * x * e⁻¹) (e := -1 * (k : 𝕜))
    (r := (a * d⁻¹ + c * x * e⁻¹) ^ (-k)) (-k) hl (by push_cast; ring) rfl
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * x + c * x ^ 2) (e := (k : 𝕜) + 1 * 2⁻¹)
    (r := I.root (a + b * x + c * x ^ 2) 2 *
      ((d + e * x) ^ k * (a * d⁻¹ + c * x * e⁻¹) ^ k)) k (L.root_pow _ _ H3 hQ)
    (by push_cast; ring) (by rw [← mul_zpow, ← hf])
  have hz : (a * d⁻¹ + c * x * e⁻¹) ^ (-k) * (a * d⁻¹ + c * x * e⁻¹) ^ k = 1 := by
    rw [← zpow_add₀ hl, neg_add_cancel, zpow_zero]
  refine ⟨by tauto, ?_⟩
  rw [hp1.2, hp2.2, hp3.2]
  linear_combination ((d + e * x) ^ k * P.pow (f + g * x) n * I.root (a + b * x + c * x ^ 2) 2) * hz

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand_holds_real : rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand_holds_complex : rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewritingWithNonzeroRadicand_holds_of_laws InterpretationLaws.complex .complex

/-- RUBI release #8: combine two powers on their common real domain. -/
def rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal : CalculusRule := { rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:8"
  conditions := [.eq (.var "m") (.var "n"),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0)] }

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal_holds_real : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal.HoldsForAllExponents .real := by
  intro env hcs t hF
  let K := PowerDerivativeLaws.real
  simp [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewritingWithPowerProductReal, rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hrel⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have factor (z : ℝ) : d * f + e * g * z ^ 2 = (d + e * z) * (f + g * z) := by
    linear_combination -z * hrel
  have step (z : ℝ) (h₁ : PowerExtension.real.powDefined (d + e * z) m) (h₂ : PowerExtension.real.powDefined (f + g * z) m) :
      PowerExtension.real.powDefined (d * f + e * g * z ^ 2) m ∧
      PowerExtension.real.pow (d * f + e * g * z ^ 2) m = PowerExtension.real.pow (d + e * z) m * PowerExtension.real.pow (f + g * z) m := by
    rw [factor]
    by_cases hi : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hi
      have h₁₀ := K.ne_zero _ _ h₁
      have h₂₀ := K.ne_zero _ _ h₂
      have h₀ := mul_ne_zero h₁₀ h₂₀
      exact ⟨K.int_defined _ j h₀, by rw [K.pow_int _ j, K.pow_int _ j, K.pow_int _ j, mul_zpow]⟩
    · have hx := h₁.resolve_right (fun h => hi h.2)
      have hy := h₂.resolve_right (fun h => hi h.2)
      exact ⟨Or.inl (mul_pos hx hy), Real.mul_rpow hx.le hy.le⟩
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).1
  rwa [(step t hL.self_of_nhds hM.self_of_nhds).2] at h

end OSR.Rubi
