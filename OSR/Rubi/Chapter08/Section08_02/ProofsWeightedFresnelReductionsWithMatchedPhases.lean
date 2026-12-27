module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules035To050OfXPowerTimesSinOrCosTimesPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.HypergeometricIntegrals
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Reductions of weighted Fresnel integrals with matched quadratic phases -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem nonzero_matched_phase (S : SignSymmetryLaws I) {d b : 𝕜}
    (hphase : d ^ 2 = I.pi ^ 2 * 4⁻¹ * b ^ 4) (hb : b ≠ 0) : d ≠ 0 := by
  intro h
  rw [h, zero_pow (by decide)] at hphase
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ S.pi_ne) (inv_ne_zero (by norm_num)))
    (pow_ne_zero _ hb)) hphase.symm

private theorem fresnelC_mul_derivative_of_phase (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜}
    (hG : FresnelCHeadHasItsMeaning I G) {b d t : 𝕜}
    (h : d ^ 2 = I.pi ^ 2 * 4⁻¹ * b ^ 4 ∨ b = 0) :
    HasDerivAt (fun v => G (b * v)) (I.cos (d * t ^ 2) * b) t := by
  by_cases hb : b = 0
  · simp [hb]; exact hasDerivAt_const t _
  · obtain ⟨_, _, _, hd⟩ := exists_sign_hasDerivAt_fresnelC_mul S hG (h.resolve_right hb) hb
    exact hd

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #37. -/
def rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction with
  id := "integration.rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:37"
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads

theorem rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.conditions rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.body rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.result rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hb⟩ := hcs
  have hd := nonzero_matched_phase S hphase hb
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) hphase hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

theorem rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

theorem rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #38. -/
def rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction with
  id := "integration.rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:38"
  conditions := [.or (.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4)))) (.eq (.var "b") (.int 0)),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads

theorem rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.conditions rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.body rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.result rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hd⟩ := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := fresnelC_mul_derivative_of_phase S hC (t := t) hphase
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  field_simp
  ring

theorem rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

theorem rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #39. -/
def rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction with
  id := "integration.rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:39"
  conditions := [.or (.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4)))) (.eq (.var "d") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 2)) (.int 0)] }

noncomputable def rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads

theorem rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.conditions rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.body rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.result rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hb, hm, hm2⟩ := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hp2 := K.hasDerivAt_pow_sub_one h2.self_of_nhds
  rw [show m + 2 - 1 = m + 1 by ring, e1] at hp2
  rcases hphase with hphase | rfl
  swap
  · have hsin : I.sin 0 = 0 := by
      have h := S.sin_neg 0
      rw [neg_zero] at h
      linear_combination h / 2
    refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
    simp only [mul_zero, zero_mul, hsin, neg_zero, add_zero, zero_add] at H1 H2 ⊢
    exact hasDerivAt_const t 0
  have hd := nonzero_matched_phase S hphase hb
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) hphase hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.cos_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

theorem rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

theorem rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #40. -/
def rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction with
  id := "integration.rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:40"
  conditions := [.or (.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4)))) (.eq (.var "b") (.int 0)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 2)) (.int 0)] }

noncomputable def rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads

theorem rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.conditions rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.body rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.result rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hm, hm2⟩ := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hp2 := K.hasDerivAt_pow_sub_one h2.self_of_nhds
  rw [show m + 2 - 1 = m + 1 by ring, e1] at hp2
  have hg := fresnelC_mul_derivative_of_phase S hC (t := t) hphase
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.cos_two, show I.sin (d * t ^ 2) ^ 2 = 1 - I.cos (d * t ^ 2) ^ 2 from
    eq_sub_of_add_eq h6]
  field_simp
  ring

theorem rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

theorem rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #45. -/
def rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction with
  id := "integration.rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:45"
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads

theorem rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.conditions rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.body rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.result rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hb⟩ := hcs
  have hd := nonzero_matched_phase S hphase hb
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) hphase hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

theorem rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

theorem rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #46. -/
def rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction with
  id := "integration.rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:46"
  conditions := [.or (.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4)))) (.eq (.var "b") (.int 0)),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads

theorem rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.conditions rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.body rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.result rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hd⟩ := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := fresnelC_mul_derivative_of_phase S hC (t := t) hphase
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2]
  field_simp
  ring

theorem rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

theorem rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #47. -/
def rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction with
  id := "integration.rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:47"
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads

theorem rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.conditions rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.body rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.result rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hb, hm⟩ := hcs
  have hd := nonzero_matched_phase S hphase hb
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) hphase hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

theorem rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

theorem rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReductionWithMatchedPhase.heads, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- Keep the frequency and value conditions for the printed reduction in RUBI 8.2 #48. -/
def rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase : CalculusRule := { rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction with
  id := "integration.rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:48"
  conditions := [.or (.or (.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4)))) (.eq (.var "b") (.int 0))) (.eq (.var "d") (.int 0)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads : List HeadSemantics := rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads

theorem rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.conditions rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.body rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.result rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  obtain ⟨hphase, hm⟩ := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  rcases hphase with hphase | rfl
  swap
  · have hsin : I.sin 0 = 0 := by
      have h := S.sin_neg 0
      rw [neg_zero] at h
      linear_combination h / 2
    refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
    simp only [mul_zero, zero_mul, hsin, neg_zero, add_zero, zero_add] at H1 H2 ⊢
    simpa only [mul_zero, neg_mul] using H1.const_mul (- (b * ((m + 1)⁻¹ * 2⁻¹)))
  have hg := fresnelC_mul_derivative_of_phase S hC (t := t) hphase
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  field_simp
  ring

theorem rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

theorem rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReductionWithMatchedPhase.heads, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

end OSR.Rubi
