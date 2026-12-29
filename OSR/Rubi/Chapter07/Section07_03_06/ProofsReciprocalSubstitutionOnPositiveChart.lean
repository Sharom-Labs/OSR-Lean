module

public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules052To060OfExpOfArccothAndXPowerBySubstitution
public import OSR.Toolkit.RealWrittenSquareFactor
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReciprocalLocalFactor
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ScaledConjugatePowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # The exact reciprocal coordinate chart for the written signed power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The positive-chart analogue of the integral reciprocal power identity. -/
private theorem pow_mul_positive_coordinate {E : HeadInterpretation ℝ} {t U p : ℝ}
    (ht : 0 < t) (h : (PowerExtension.realWithHeads E).powDefined (t * U) p)
    (hp : ¬ ∃ j : ℤ, p = j) :
    ∃ T : ℝ, T ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined U p ∧
    (PowerExtension.realWithHeads E).pow (t * U) p = T * (PowerExtension.realWithHeads E).pow U p ∧
      ∀ q, (PowerExtension.realWithHeads E).powDefined t⁻¹ q →
        (PowerExtension.realWithHeads E).powDefined t⁻¹ (q + p) ∧
        (PowerExtension.realWithHeads E).pow t⁻¹ (q + p) = (PowerExtension.realWithHeads E).pow t⁻¹ q * T⁻¹ := by
  have hU := (mul_pos_iff_of_pos_left ht).1 (h.resolve_right (fun h => hp h.2))
  refine ⟨t ^ p, (Real.rpow_pos_of_pos ht _).ne', .inl hU, Real.mul_rpow ht.le hU.le,
    fun q _ => ⟨.inl (inv_pos.2 ht), ?_⟩⟩
  simp only [realWithHeads_pow, Real.rpow_add (inv_pos.2 ht), Real.inv_rpow ht.le]

/-- Keep `d ≠ 0` and the integral branch; another chart has both `d` and the coordinate positive. -/
def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart : CalculusRule := { rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm with
  id := "integration.rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:59"
  conditions := [.or (.int (.var "p")) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0),
    writtenSquareFactorCondition (.var "x") rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.body] }

def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart.heads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.differByPositiveReal, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart.heads], fun E hE => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow (env "d") (env "p") * (PowerExtension.realWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "m"), fun t ht => ?_⟩
  have hc' : ConditionHolds (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (writtenSquareFactorCondition (.var "x") rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.body) := hc.2.2.1
  have hchart := writtenSquareFactorCondition_at
    (hE Heads.differByPositiveReal (by simp [rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart.heads]) _ rfl)
    ((L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 hc') trivial
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)
  simp only [evalWithPowers, Function.update_self] at hchart
  simp only [rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealFormOnPositiveChart, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨hp, d0, _⟩ := hc
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  have hdChart : (∃ j : ℤ, env "p" = j) ∨ 0 < env "d" := hp
  have hsplit := hchart.elim (fun h => L.pow_mul_int h hU) (fun h => by
    by_cases hi : ∃ j : ℤ, env "p" = j
    · exact L.pow_mul_int hi hU
    · exact pow_mul_positive_coordinate h hU hi)
  obtain ⟨T, T0, u1, u2, u3⟩ := hsplit
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J hdChart d0 rfl u1
  have q2 : (PowerExtension.realWithHeads E).powDefined t⁻¹ 2 := by simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have p2 : (PowerExtension.realWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  obtain ⟨y1, y2⟩ := u3 2 q2
  rw [add_comm] at y1 y2
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (HasLogarithmicDerivativeAt.const (L.pow_ne d1) t)).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, d3, eN, p2]
    have y1 := y0 (env "m")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- For `e = 1`, `m = 1/2`, the coordinate is positive wherever the source power has a value. -/
theorem reciprocal_positive_chart_of_half_order {E : HeadInterpretation ℝ} {x : ℝ}
    (h : (PowerExtension.realWithHeads E).powDefined (1 * x) (1 / 2)) : 0 < x := by
  rcases h with h | ⟨_, j, hj⟩
  · simpa using h
  · have hj₀ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < (j : ℝ) by linarith)
    have hj₁ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    omega

end OSR.Rubi
