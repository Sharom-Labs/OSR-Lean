module

public import OSR.Rubi.Chapter05.Section05_01_06.ProofsCosineIntegralOfArcsinOffArgumentCut
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # The real arcsine chart for the written cosine integrals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The positive argument chart is limited exactly by the endpoint limit of the shifted angle. -/
theorem real_arcsin_quadratic_positive_angle_iff {A c d : ℝ} (hc : c ^ 2 = 1) (hd : c * d < 0) :
    (∃ t : ℝ, 0 < t ∧ -1 < c + d * t ^ 2 ∧ c + d * t ^ 2 < 1 ∧
      0 < A + c * Real.arcsin (c + d * t ^ 2)) ↔ 0 < A + Real.pi / 2 := by
  rcases (sq_eq_one_iff.1 hc) with rfl | rfl
  · simp only [one_mul] at hd ⊢
    constructor
    · rintro ⟨t, -, -, ht, h⟩
      linarith [Real.arcsin_lt_pi_div_two.2 ht]
    · intro h
      have f : Continuous (fun t : ℝ => 1 + d * t ^ 2) := by fun_prop
      have g : Continuous (fun t : ℝ => A + Real.arcsin (1 + d * t ^ 2)) := by fun_prop
      have hn : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < 1 + d * t ^ 2 :=
        f.continuousAt.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1 + d * 0 ^ 2))
      have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < A + Real.arcsin (1 + d * t ^ 2) :=
        g.continuousAt.eventually (lt_mem_nhds (by simpa [Real.arcsin_one] using h))
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hl, hh⟩ := (hpos.and ((hn.and hp).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t, ht, hl, by linarith [mul_neg_of_neg_of_pos hd (sq_pos_of_pos ht)], hh⟩
  · simp only [neg_mul, one_mul] at hd ⊢
    constructor
    · rintro ⟨t, -, ht, -, h⟩
      linarith [Real.neg_pi_div_two_lt_arcsin.2 ht]
    · intro h
      have f : Continuous (fun t : ℝ => -1 + d * t ^ 2) := by fun_prop
      have g : Continuous (fun t : ℝ => A + -Real.arcsin (-1 + d * t ^ 2)) := by fun_prop
      have hn : ∀ᶠ t in 𝓝 (0 : ℝ), -1 + d * t ^ 2 < 1 :=
        f.continuousAt.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) + d * 0 ^ 2 < 1))
      have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < A + -Real.arcsin (-1 + d * t ^ 2) :=
        g.continuousAt.eventually (lt_mem_nhds (by simpa [Real.arcsin_neg, Real.arcsin_one] using h))
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hu, hh⟩ := (hpos.and ((hn.and hp).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t, ht, by linarith [mul_pos (neg_lt_zero.mp hd) (sq_pos_of_pos ht)], hu, hh⟩

/-- The written inverse-sine derivative requires an interior argument. -/
def realCosIntegralRadicand : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))

/-- The sharp endpoint bound allows the written positive argument on a nonempty chart. -/
def realCosIntegralShiftBound : Condition :=
  .gt (.app2 .mul (.var "c") (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ci Si : 𝕜 → 𝕜} {DC DS : Set 𝕜}

def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart : CalculusRule := { rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut with
  id := "integration.rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:14"
  offCutComplex := []
  offCutReal := [realCosIntegralRadicand, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions ++ [.ne (.var "d") (.int 0), realCosIntegralShiftBound] }

def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads : List HeadSemantics := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads

private theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [realCosIntegralRadicand, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, realCosIntegralRadicand, realCosIntegralShiftBound, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two, intValue_real_two, intValue_real_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  obtain ⟨hc, hb0, hd, _⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD] with v h1 h2 h3 h4
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := d⁻¹ * (b⁻¹ * 2⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := d⁻¹ * (b⁻¹ * 2⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(b⁻¹ * 2⁻¹ * ((c * I.cos (a * (b⁻¹ * 2⁻¹)) - I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a
      + b * θ v) * (c * (b⁻¹ * 2⁻¹))) +
    (c * I.cos (a * (b⁻¹ * 2⁻¹)) + I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))))) * h7 +
    ((I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹ * d⁻¹ * b⁻¹ * 2⁻¹ * I.cos (a * (b⁻¹ *
        2⁻¹)) *
      (Ci ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))) + Si ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))))) * hc

def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart : CalculusRule := { rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut with
  id := "integration.rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:23"
  offCutComplex := []
  offCutReal := [realCosIntegralRadicand, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions ++ [.ne (.var "d") (.int 0), realCosIntegralShiftBound] }

def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads : List HeadSemantics := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads

private theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [realCosIntegralRadicand, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, realCosIntegralRadicand, realCosIntegralShiftBound, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  have h04 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h02 h02
  obtain ⟨hc, hb0, hd, _⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.root_eq_half_arcsin (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, h04]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) (h := -(d⁻¹ * (b⁻¹ * 2⁻¹)))
      hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) e1 (by
      rfl))
    (by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2 - ((b ^ 2)⁻¹ * 4⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c *
        (b⁻¹ * 2⁻¹))))) * h7

end

private theorem real_arcsin_cosIntegral_near {a b c d : ℝ} (hb : b ≠ 0) (hc : c ^ 2 = 1)
    (hd : d ≠ 0) (hs : 0 < c * (a * b⁻¹) + Real.pi / 2)
    (hsource : ∃ x : ℝ, x ≠ 0 ∧ -1 ≤ c + d * x ^ 2 ∧ c + d * x ^ 2 ≤ 1) :
    ∃ t : ℝ, ∀ᶠ x in 𝓝 t,
      (-1 < c + d * x ^ 2 ∧ c + d * x ^ 2 < 1) ∧
      0 < c * ((2 * b)⁻¹) * (a + b * Real.arcsin (c + d * x ^ 2)) := by
  obtain ⟨x, hx, hxl, hxu⟩ := hsource
  have hcD : c * d < 0 := by
    have hx2 := sq_pos_of_ne_zero hx
    rcases sq_eq_one_iff.1 hc with rfl | rfl
    · rw [one_mul]
      by_contra! h
      linarith [mul_pos (lt_of_le_of_ne h (Ne.symm hd)) hx2]
    · rw [neg_one_mul, neg_lt_zero]
      by_contra! h
      linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne h hd) hx2]
  obtain ⟨t, -, hl, hu, hpos⟩ := (real_arcsin_quadratic_positive_angle_iff hc hcD).2 hs
  have f : Continuous (fun x : ℝ => c + d * x ^ 2) := by fun_prop
  have g : Continuous (fun x : ℝ => c * (a * b⁻¹) + c * Real.arcsin (c + d * x ^ 2)) := by fun_prop
  refine ⟨t, ?_⟩
  filter_upwards [f.continuousAt.eventually (lt_mem_nhds hl), f.continuousAt.eventually (gt_mem_nhds hu),
    g.continuousAt.eventually (lt_mem_nhds hpos)] with y hyl hyu hy
  refine ⟨⟨hyl, hyu⟩, ?_⟩
  convert half_pos hy using 1
  field_simp

theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart .real :=
    .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral, Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · intro env hcs hF
    obtain ⟨t, hF⟩ := hF
    let K := PowerDerivativeLaws.realWithHeads E
    have hcs' : (env "c") ^ 2 = 1 ∧ env "b" ≠ 0 ∧ env "d" ≠ 0 ∧
        0 < env "c" * (env "a" * (env "b")⁻¹) + Real.pi / 2 := by
      simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, realCosIntegralShiftBound, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_neg_one, K.pow_two, intValue_real_two, intValue_real_neg_one] at hcs
      obtain ⟨hc, hb, hd, hshift⟩ := hcs
      refine ⟨by rcases hc with h | h <;> rw [h] <;> norm_num, hb, hd, ?_⟩
      have hs := hshift.2
      linarith
    obtain ⟨hc, hb, hd, hs⟩ := hcs'
    have hv : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := eventually_ne_zero_linear 0 one_ne_zero t |>.mono (fun v hv => by simpa using hv)
    obtain ⟨x, hx⟩ := (hv.and (hF.filter_mono nhdsWithin_le_nhds)).exists
    have hl : -1 ≤ env "c" + env "d" * x ^ 2 ∧ env "c" + env "d" * x ^ 2 ≤ 1 := by
      have h := hx.2
      simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two] at h
      tauto
    obtain ⟨z, hz⟩ := real_arcsin_cosIntegral_near hb hc hd hs ⟨x, hx.1, hl⟩
    refine ⟨z, hz.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · have hne : env "a" + env "b" * Real.arcsin (env "c" + env "d" * v ^ 2) ≠ 0 :=
        right_ne_zero_of_mul hv.2.ne'
      simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, hne,
        hv.1.1.le, hv.1.2.le, intValue_real_two, intValue_real_neg_one]
    · intro e he
      simp only [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have hp : (0 : ℝ) < 1 + -1 * (env "c" + env "d" * v ^ 2) ^ 2 := by
          nlinarith [mul_pos (sub_pos.2 hv.1.2) (show 0 < 1 + (env "c" + env "d" * v ^ 2) by linarith [hv.1.1])]
        simpa [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, realCosIntegralRadicand, DefinedWithPowers, evalWithPowers, K.pow_two, intValue_real_two] using hp
      · simpa [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hb,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hv.1.1.le, hv.1.2.le, intValue_real_two, intValue_real_neg_one] using hv.2
  · exact rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial) (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart .real :=
    .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral, Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · intro env hcs hF
    obtain ⟨t, hF⟩ := hF
    let K := PowerDerivativeLaws.realWithHeads E
    have hcs' : (env "c") ^ 2 = 1 ∧ env "b" ≠ 0 ∧ env "d" ≠ 0 ∧
        0 < env "c" * (env "a" * (env "b")⁻¹) + Real.pi / 2 := by
      simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, realCosIntegralShiftBound, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_neg_one, K.pow_two, intValue_real_two, intValue_real_neg_one] at hcs
      obtain ⟨hc, hb, hd, hshift⟩ := hcs
      refine ⟨by rcases hc with h | h <;> rw [h] <;> norm_num, hb, hd, ?_⟩
      have hs := hshift.2
      linarith
    obtain ⟨hc, hb, hd, hs⟩ := hcs'
    have hv : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := eventually_ne_zero_linear 0 one_ne_zero t |>.mono (fun v hv => by simpa using hv)
    obtain ⟨x, hx⟩ := (hv.and (hF.filter_mono nhdsWithin_le_nhds)).exists
    have hl : -1 ≤ env "c" + env "d" * x ^ 2 ∧ env "c" + env "d" * x ^ 2 ≤ 1 := by
      have h := hx.2
      simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two] at h
      tauto
    obtain ⟨z, hz⟩ := real_arcsin_cosIntegral_near hb hc hd hs ⟨x, hx.1, hl⟩
    refine ⟨z, hz.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · have hne : env "a" + env "b" * Real.arcsin (env "c" + env "d" * v ^ 2) ≠ 0 :=
        right_ne_zero_of_mul hv.2.ne'
      simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, hne,
        hv.1.1.le, hv.1.2.le, intValue_real_two, intValue_real_neg_one]
    · intro e he
      simp only [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have hp : (0 : ℝ) < 1 + -1 * (env "c" + env "d" * v ^ 2) ^ 2 := by
          nlinarith [mul_pos (sub_pos.2 hv.1.2) (show 0 < 1 + (env "c" + env "d" * v ^ 2) by linarith [hv.1.1])]
        simpa [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, realCosIntegralRadicand, DefinedWithPowers, evalWithPowers, K.pow_two, intValue_real_two] using hp
      · simpa [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hb,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hv.1.1.le, hv.1.2.le, intValue_real_two, intValue_real_neg_one] using hv.2
  · exact rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormOnPositiveCosIntegralChart.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial) (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

/-- At `a = 0`, `b = c = 1`, `d = -1`, and `x = 3/4` both new real cut tests hold. -/
theorem real_cosIntegral_arcsin_chart_instance :
    let y : ℝ := 1 - (3 / 4) ^ 2
    0 < 1 - y ^ 2 ∧ 0 < Real.arcsin y / 2 ∧ (0 : ℝ) < Real.pi / 2 := by
  have hy := Real.arcsin_pos.2 (show (0 : ℝ) < 1 - (3 / 4) ^ 2 by norm_num)
  exact ⟨by norm_num, half_pos hy, half_pos Real.pi_pos⟩

end OSR.Rubi
