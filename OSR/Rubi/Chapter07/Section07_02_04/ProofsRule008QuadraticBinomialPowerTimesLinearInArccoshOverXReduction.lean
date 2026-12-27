module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_02_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.result rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true) 2 Toolkit.arccosh_over_x_reduction_nonvacuous_at_sample.1 Toolkit.arccosh_over_x_reduction_nonvacuous_at_sample.2.1
  exact ⟨rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals[0]!, by simp [rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction],Toolkit.false_of_arccosh_log_weight_residual_defined _ Toolkit.arccosh_over_x_reduction_nonvacuous_at_sample.1 2⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `√(1 + c x) √(-1 + c x)` has derivative `c² x / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem Section07_02_04.hasDerivAt_product_of_conjugate_sqrts {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.sqrt (1 + c * w) * Real.sqrt (-1 + c * w))
      (c ^ 2 * t * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have l1 : HasDerivAt (fun w => 1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  have l2 : HasDerivAt (fun w => -1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (-1)
  have u0 : Real.sqrt (1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  have w0 : Real.sqrt (-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine ((l1.sqrt (by linarith)).mul (l2.sqrt (by linarith))).congr_deriv ?_
  have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
  field_simp
  linear_combination c * hu + c * hw

/-- `d + e x²` with `e = -c² d` splits as `(-d) (1 + c x) (-1 + c x)` under a power. -/
theorem Section07_02_04.quadratic_rpow_eq_product_of_linear_rpows {d c p x : ℝ} (hx : 1 < c * x) (h : d < 0 ∨ ∃ k : ℤ, p = k) :
    (d + -(c ^ 2 * d) * x ^ 2) ^ p = (-d) ^ p * ((1 + c * x) ^ p * (-1 + c * x) ^ p) := by
  rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring]
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow (by linarith) (mul_nonneg (by linarith) (by linarith)),
      Real.mul_rpow (by linarith) (by linarith)]
  · simp only [Real.rpow_intCast, mul_zpow]

theorem Section07_02_04.rpow_sub_half_eq_mul_inv_sqrt {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
theorem Section07_02_04.pos_of_rpow_three_halves_defined {u : ℝ}
    (h : (∃ n, FieldInterpretation.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).1 hm) (Toolkit.three_halves_ne_intCast m)
  · exact h
  · exact absurd hk (Toolkit.three_halves_ne_intCast k)

end

end OSR.Rubi

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.result rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x - 1)) * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c * x + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1) k1 (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow])
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hn3 : 1 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hb1 : (1 + c * x) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := by
    rw [show 1 + c * x = (c * x + 1) by ring, hz4]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + c * x) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + c * x) 2 * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)) hn3)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn4 : -1 + c * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hb2 : (-1 + c * x) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := by
    rw [show -1 + c * x = (c * x - 1) by ring, hz3]
  have hp5 := L.pow_eq_of_half_integer_exponent (v := -1 + c * x) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (-1 + c * x) 2 * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹)) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1)) hn4)
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn5 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2) H4 (by ring)
  refine ⟨⟨⟨hp4.1, hp5.1⟩, ⟨hp6.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arccosh hc H6 hn5 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + c * x) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c * I.root (-1 + c * x) 2)) / (2 * (k1 : 𝕜) * I.root (1 + c * x) 2 * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hs2 := L.root_sq (-1 + c * x) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c)) / (2 * (k1 : 𝕜) * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2 * (c * x - 1))) hs2 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + c * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1) ((hc.root _ H6).2.2))
  have hx3 : I.root (-1 + c * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1) hn5)
  have hn6 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (-1 : 𝕜) ^ k1 = X1 at *
  generalize d ^ k1 = X2 at *
  generalize (c * x - 1) ^ k1 = X3 at *
  generalize (c * x + 1) ^ k1 = X4 at *
  generalize I.root (1 + c * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.fn .arccosh (c * x) = X7 at *
  generalize eD1 : c * x - 1 = D1 at *
  generalize eD2 : c * x + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_real : rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.HoldsForAllExponents .real := rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_complex : rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end

end OSR.Rubi
