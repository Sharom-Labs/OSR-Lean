module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules019To034OfExpSinOrCosTimesPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.HypergeometricIntegrals

@[expose] public section
noncomputable section

/-! Cosine is even: use the chain-rule prefactor `1 / b` for either sign of the frequency. -/
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The release lists only the squared-frequency test. -/
def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted : CalculusRule :=
  { rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution with
    id := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.id ++ "AsPrinted"
    conditions := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.conditions.take 1 }

noncomputable def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads : List HeadSemantics := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads

/-- Retain the source and its squared-frequency test; only correct the prefactor. -/
def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale : CalculusRule :=
  { rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted with
    id := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.id ++ "WithReciprocalScale",
    result := .app2 .mul (.pow (.var "b") (.int (-1))) (.var "I1") }

noncomputable def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads : List HeadSemantics := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 8.2 #24 for either sign of the frequency, in any interpretation with these laws. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) (hG0 : G 0 = 0) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.conditions rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.body rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.result rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.integrals rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, List.take_succ_cons, List.take_zero, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b, env "n" = n at *
  have hb : b ≠ 0 := by
    intro hz
    have h := K.ne_zero _ _ hF.self_of_nhds
    exact h (by simp [hz, hG0])
  have hd : d ^ 2 = (I.pi * 2⁻¹ * b ^ 2) ^ 2 := by
    rwa [show (I.pi * 2⁻¹ * b ^ 2) ^ 2 = I.pi ^ 2 * (4 : 𝕜)⁻¹ * b ^ 4 by ring]
  have hg := hC.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  have hcos : I.cos (I.pi * 2⁻¹ * (b * t) ^ 2) = I.cos (d * t ^ 2) := by
    rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = (I.pi * 2⁻¹ * b ^ 2) * t ^ 2 by ring]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with h | h
    · rw [h]
    · rw [h, neg_mul, S.cos_neg]
  rw [hcos] at hg
  refine ⟨eventually_nhds_pow_defined K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #24 for either sign of the frequency, over ℝ. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE) (by simp [Heads.realFresnelC])⟩

/-- RUBI 8.2 #24 for either sign of the frequency, over ℂ. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE) (by simpa [Heads.realFresnelC] using Heads.complexFresnelC_ofReal 0)⟩


private theorem fresnel_cos_negative_wrong_slope (K : PowerDerivativeLaws I P) (S : SignSymmetryLaws I)
    {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) (hpow : P.powDefined (G (2⁻¹ : 𝕜)) 1)
    (hnz : G (2⁻¹ : 𝕜) * I.cos (I.pi * 2⁻¹ * (2⁻¹ : 𝕜) ^ 2) ≠ 0) :
    ¬ SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.conditions rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.body rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.result rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.integrals rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.substs := by
  intro h
  let env : String → 𝕜 := fun s => if s = "d" then -(I.pi * 2⁻¹) else 1
  have hπ := S.pi_ne
  have hcs : ∀ c ∈ rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.conditions, ConditionHoldsWithPowers I P env c := by
    simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, List.take_succ_cons, List.take_zero, env, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, K.pow_two, pow_four_of_powerDerivativeLaws K, K.pow_neg_one, hπ]
    ring
  have hF : ∀ᶠ v : 𝕜 in 𝓝 (2⁻¹ : 𝕜), DefinedWithPowers I P (Function.update env "x" v) rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.body := by
    filter_upwards [(hC.deriv (2⁻¹ : 𝕜)).continuousAt.eventually (eventually_nhds_pow_defined K hpow)] with v hv
    simpa [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, env, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hC.head, hC.dom] using hv
  have H := (h env hcs (2⁻¹ : 𝕜) hF).2
  simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, List.take_succ_cons, List.take_zero, env, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    evalWithPowers, evalArgumentsWithPowers, hC.head, K.pow_one, K.pow_two, K.pow_neg_one, S.cos_neg] at H
  have dG := hC.deriv (2⁻¹ : 𝕜)
  have hcoeff : I.pi * (2 * I.pi⁻¹ * 2⁻¹) = 1 := by field_simp
  have A := (H (fun _ v => v * G (2⁻¹ : 𝕜)) (by simpa using
    ((hasDerivAt_id' (G (2⁻¹ : 𝕜))).mul_const (G (2⁻¹ : 𝕜))))).2
  rw [hcoeff] at A
  have B := (dG.mul_const (G (2⁻¹ : 𝕜))).const_mul (-1)
  have hEq := (by simpa only [← inv_pow] using A : HasDerivAt
    (fun v => -(1 * (G v * G 2⁻¹))) (I.cos (I.pi * 2⁻¹ * 2⁻¹ ^ 2) * G 2⁻¹) 2⁻¹).unique
    (by simpa only [one_mul, neg_one_mul] using B)
  apply hnz
  linear_combination (1 / 2 : 𝕜) * hEq


private theorem cos_fresnel_positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2⁻¹) :
    0 < Real.cos (Real.pi * x ^ 2 / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  change -(Real.pi / 2) < Real.pi * x ^ 2 / 2 ∧ Real.pi * x ^ 2 / 2 < Real.pi / 2
  constructor
  · have hp := mul_nonneg Real.pi_pos.le (sq_nonneg x)
    linarith [Real.pi_pos]
  · have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    nlinarith [mul_lt_mul_of_pos_left hx2 Real.pi_pos]

private theorem fresnel_positive_half : 0 < Heads.realFresnelC (2⁻¹ : ℝ) := by
  have hm : StrictMonoOn Heads.realFresnelC (Set.Icc (0 : ℝ) 2⁻¹) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x _ => (Heads.hasDerivAt_realFresnelC x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [(Heads.hasDerivAt_realFresnelC x).deriv]
    exact cos_fresnel_positive (interior_subset hx)
  simpa [show Heads.realFresnelC 0 = 0 by simp [Heads.realFresnelC]] using
    hm (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ by norm_num)
      (show (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ by norm_num) (by norm_num : (0 : ℝ) < 2⁻¹)

/-- For `b = n = 1` and `d = -π/2` the source at `x = 1/2` is nonzero,
    but the printed prefactor gives the opposite derivative. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_not_holds_real :
    ¬ rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hC := FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE
  apply fresnel_cos_negative_wrong_slope (PowerDerivativeLaws.realWithHeads E) (SignSymmetryLaws.real E) hC ?_ ?_ (h.2 E hE)
  · exact Or.inl fresnel_positive_half
  · apply mul_ne_zero fresnel_positive_half.ne'
    change Real.cos (Real.pi * 2⁻¹ * (2⁻¹ : ℝ) ^ 2) ≠ 0
    simpa [div_eq_mul_inv, mul_right_comm] using (cos_fresnel_positive (x := 2⁻¹) (by norm_num)).ne'

/-- The same point `x = 1/2` is interior over ℂ; the Fresnel and cosine values there
    agree with the real values and the printed prefactor still reverses the derivative. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hC := FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE
  have hf : Heads.complexFresnelC (2⁻¹ : ℂ) = (Heads.realFresnelC (2⁻¹ : ℝ) : ℂ) := by
    simpa using Heads.complexFresnelC_ofReal (2⁻¹ : ℝ)
  apply fresnel_cos_negative_wrong_slope (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E) hC ?_ ?_ (h.2 E hE)
  · left
    rw [hf]
    exact Complex.ofReal_mem_slitPlane.2 fresnel_positive_half
  · apply mul_ne_zero (hf ▸ Complex.ofReal_ne_zero.2 fresnel_positive_half.ne')
    change Complex.cos ((Real.pi : ℂ) * 2⁻¹ * 2⁻¹ ^ 2) ≠ 0
    have hc : Real.cos (Real.pi * (2⁻¹ : ℝ) ^ 2 / 2) ≠ 0 :=
      (cos_fresnel_positive (x := 2⁻¹) (by norm_num)).ne'
    simpa [div_eq_mul_inv, mul_right_comm] using Complex.ofReal_ne_zero.2 hc

end OSR.Rubi
