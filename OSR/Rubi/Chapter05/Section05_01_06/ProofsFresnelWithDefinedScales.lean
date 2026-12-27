module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules009To022
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.HalfShiftInverseWeight
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # Fresnel forms for quadratic inverse angles: powers of `a + b θ` with `FresnelC` and `FresnelS`

`θ` is `arccos (±1 + d x²)` or `arcsin (c + d x²)` with `c² = 1`.  The integrals are those of
`OSR.Toolkit.HalfAngleIntegralFunctions`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {GS GC : 𝕜 → 𝕜}

/-- The Fresnel coefficient needs the written nonzero root, not a positive real scale. -/
def rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot : CalculusRule := { rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:17"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1), .ne (.var "d") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.int 0)] }

noncomputable def rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads : List HeadSemantics := rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

private theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, c1⟩ := hcs
  have hb0 : b ≠ 0 := fun hb => pow_ne_zero 2 c1.2 ((C.inv.root_sq _ c1.1).trans (by rw [hb, zero_mul]))
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have k2 := C.inv.root_sq _ c1.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  have k3 := C.sign.rootPi_sq
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, hpi1]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (m := (I.root I.pi 2)⁻¹ * (I.root (b * c) 2)⁻¹) hS hC hb0 hc
    (by
      rw [mul_pow, inv_pow, inv_pow, k3, k2]
      have := C.sign.pi_ne
      field_simp
      linear_combination -hc) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := d⁻¹ * b⁻¹) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * I.root I.pi 2 * (I.root (b * c) 2)⁻¹) e2 (by
      have h7 := c1.2
      generalize I.root (b * c) 2 = r at *
      field_simp
      linear_combination -k2))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(I.root I.pi 2 * (I.root (b * c) 2)⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC ((I.root I.pi 2)⁻¹ * (I.root (b *
        c) 2)⁻¹ * I.root (a + b * θ v) 2) + (I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹)))
        * GS ((I.root I.pi 2)⁻¹ * (I.root (b * c) 2)⁻¹ * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #17 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #17 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩


/-- The written Fresnel scale needs a value but need not be positive real. -/
def rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale : CalculusRule := { rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:9"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1), .ne (.var "d") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.int 2)) (.int 0)] }

noncomputable def rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads : List HeadSemantics := rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

private theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb.1.1
  have hu := H.linear_in_angle_ne_zero C hb0 h02 hr
  have c1 := And.intro hb.1.2 hb.2
  have hz : c * b⁻¹ ≠ 0 := mul_ne_zero hc0 (inv_ne_zero hb0)
  have hscaled := rootDefined_of_positive_scale L S (C.pos.inv _ C.pi_pos) c1.1 hz
    (v := c * (b⁻¹ * I.pi⁻¹)) (by ring)
  have hz2 : c * (b⁻¹ * I.pi⁻¹) ≠ 0 := by
    simpa only [mul_assoc] using mul_ne_zero hz (inv_ne_zero C.sign.pi_ne)
  have c2 := And.intro hscaled (C.inv.root_ne_zero hscaled hz2)
  have k1 : I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 = I.root (c * b⁻¹) 2 :=
    (S.root_eq_mul_root_of_pos C.pi_pos hscaled (by have := C.sign.pi_ne; field_simp)).symm
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, c2]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear hS hC hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := c * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹) e1 (by
      rw [show c * d⁻¹ * I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹ * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 =
        c * d⁻¹ * (I.root (c * b⁻¹) 2)⁻¹ * (I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2) by ring,
            k1]
      exact inv_mul_cancel_right₀ c1.2 _))
    (by field_simp; linear_combination -hc)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 *
        I.root (a + b * θ v) 2) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GS
        (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #9 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E) (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #9 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- The written Fresnel scale needs a value but need not be positive real. -/
def rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale : CalculusRule := { rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:20"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1), .ne (.var "d") (.int 0),
    .defined (.pow (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))] }

noncomputable def rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads : List HeadSemantics := rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

private theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, I.toInt?_eq, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _)]
  obtain ⟨hc, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.root_eq_half_arcsin (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have c4 : P.powDefined (c * b⁻¹) (3 * 2⁻¹) := hb.2.resolve_left fun ⟨i, hi, _⟩ => C.not_int i hi
  have hz := K.ne_zero _ _ c4
  have hb0 : b ≠ 0 := fun h => hz (by simp [h])
  have c1 := And.intro (C.three_half _ c4).1 (C.inv.root_ne_zero (C.three_half _ c4).1 hz)
  have hz : c * b⁻¹ ≠ 0 := mul_ne_zero hc0 (inv_ne_zero hb0)
  have hscaled := rootDefined_of_positive_scale L S (C.pos.inv _ C.pi_pos) c1.1 hz
    (v := c * (b⁻¹ * I.pi⁻¹)) (by ring)
  have hz2 : c * (b⁻¹ * I.pi⁻¹) ≠ 0 := by
    simpa only [mul_assoc] using mul_ne_zero hz (inv_ne_zero C.sign.pi_ne)
  have c2 := And.intro hscaled (C.inv.root_ne_zero hscaled hz2)
  have k1 : I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 = I.root (c * b⁻¹) 2 :=
    (S.root_eq_mul_root_of_pos C.pi_pos hscaled (by have := C.sign.pi_ne; field_simp)).symm
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, hc0, c2, c4]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear hS hC hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := c * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(d⁻¹ * b⁻¹)) hb0 hr.self_of_nhds
      hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * (c * b⁻¹ * I.root (c * b⁻¹) 2) * I.root I.pi 2) e1 (by
      linear_combination c ^ 2 * d⁻¹ * b⁻¹ * I.root (c * b⁻¹) 2 * k1 + c ^ 2 * d⁻¹ * b⁻¹ * k2 +
        c * d⁻¹ * b⁻¹ * b⁻¹ * hc))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2 - (c * b⁻¹ * I.root
      (c * b⁻¹) 2 * I.root I.pi 2 *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 *
        I.root (a + b * θ v) 2) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GS
        (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #20 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E) (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #20 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

end OSR.Rubi
