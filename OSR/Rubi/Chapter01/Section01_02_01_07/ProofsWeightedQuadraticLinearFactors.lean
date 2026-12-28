module

public import OSR.Rubi.Chapter01.Section01_02_01_07.ProofsRules001To017OfPolynomialAndQuadraticPowerByRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Polynomial weights and the written affine factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The polynomial weight is carried unchanged through the two affine factors. -/
def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors : CalculusRule := { rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:11"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.heads : List HeadSemantics := []

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.conditions rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.body rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.result rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H2, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
          * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = ((b * e - c * d + c * e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H2)
  have hp3 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (b * e - c * d + c * e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp2.1, ⟨H7, H2⟩, hp3.1⟩, H9⟩, ?_⟩
  ring

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.heads],
      fun E _ => rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors.heads],
      fun E _ => rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateAtWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The polynomial weight is carried unchanged through the two affine factors. -/
def rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart : CalculusRule := { rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrected with
  id := "integration.rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:13"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.fn "k" (.args [(.var "p")]))),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart.heads : List HeadSemantics := rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrected.heads

theorem rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart.heads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart.heads, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrected.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  have hkdef := c1.elim And.left And.left
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + b * x + c * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    have hv0 : a = (d * (b * e + (-1) * c * d)) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x + c * x ^ 2) = (Real.log (d + e * x) + Real.log (a * d⁻¹ + c * x * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w2 v3).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x| ^ p * |a * d⁻¹ + c * x * e⁻¹| ^ p) = (a + b * x + c * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d + e * x) ^ m * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Pq" [x])) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x) ^ m * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Pq" [x])) * core)
      | (rw [← core]; ring)


end OSR.Rubi
