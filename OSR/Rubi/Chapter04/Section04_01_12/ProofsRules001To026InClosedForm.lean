module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules001To002
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules025To026
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md)

The Fresnel integrals of a linear argument, and `CosIntegral[d x^n]`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {GS GC Ci : 𝕜 → 𝕜} {DC : Set 𝕜}

/-- RUBI 4.1.12 #1 with the added condition, in any interpretation with these laws. -/
theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) (S : SignSymmetryLaws
    I) (hS : FresnelSHeadHasItsMeaning I GS) (hh : I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.conditions rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.body
        rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, hf, hr, hr0⟩ := hcs
  have hr2 := Q.sq _ hr
  obtain ⟨h1, h2, h3⟩ := hh
  have hpi := S.pi_ne
  refine ⟨⟨⟨h1, hr, .inl ⟨hf, hr0⟩⟩, ⟨.inl hpi, h2⟩, hr⟩, ?_⟩
  have hz : (I.root (2 * I.pi⁻¹) 2 * I.root d 2 * (e + f * t)) ^ 2 =
      2 * I.pi⁻¹ * d * (e + f * t) ^ 2 := by
    rw [mul_pow, mul_pow, Q.sq _ h2, hr2]
  refine ((hS.comp ((hasDerivAt_const_add_const_mul_id e f t).const_mul _)).const_mul _).congr_deriv ?_
  rw [hz, show I.pi * 2⁻¹ * (2 * I.pi⁻¹ * d * (e + f * t) ^ 2) = d * (e + f * t) ^ 2 by field_simp]
  generalize I.root (I.pi * 2⁻¹) 2 = r1 at *
  generalize I.root (2 * I.pi⁻¹) 2 = r2 at *
  field_simp
  linear_combination I.sin (d * (e + f * t) ^ 2) * h3

/-- RUBI 4.1.12 #1 with the added condition, over ℝ. -/
theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads
    rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads, Heads.fresnelS],
    fun E hE => rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E) (SignSymmetryLaws.real
        E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads]) hE)
      (root_half_pi_mul_root_two_div_pi_real E)⟩

/-- RUBI 4.1.12 #1 with the added condition, over ℂ. -/
theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads
    rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads, Heads.fresnelS],
    fun E hE => rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
        (SignSymmetryLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads]) hE)
      (root_half_pi_mul_root_two_div_pi_complex E)⟩

/-- RUBI 4.1.12 #2 with the added condition, in any interpretation with these laws. -/
theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) (S : SignSymmetryLaws
    I) (hC : FresnelCHeadHasItsMeaning I GC) (hh : I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.conditions rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.body
        rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hC.head,
    hC.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, hf, hr, hr0⟩ := hcs
  have hr2 := Q.sq _ hr
  obtain ⟨h1, h2, h3⟩ := hh
  have hpi := S.pi_ne
  refine ⟨⟨⟨h1, hr, .inl ⟨hf, hr0⟩⟩, ⟨.inl hpi, h2⟩, hr⟩, ?_⟩
  have hz : (I.root (2 * I.pi⁻¹) 2 * I.root d 2 * (e + f * t)) ^ 2 =
      2 * I.pi⁻¹ * d * (e + f * t) ^ 2 := by
    rw [mul_pow, mul_pow, Q.sq _ h2, hr2]
  refine ((hC.comp ((hasDerivAt_const_add_const_mul_id e f t).const_mul _)).const_mul _).congr_deriv ?_
  rw [hz, show I.pi * 2⁻¹ * (2 * I.pi⁻¹ * d * (e + f * t) ^ 2) = d * (e + f * t) ^ 2 by field_simp]
  generalize I.root (I.pi * 2⁻¹) 2 = r1 at *
  generalize I.root (2 * I.pi⁻¹) 2 = r2 at *
  field_simp
  linear_combination I.cos (d * (e + f * t) ^ 2) * h3

/-- RUBI 4.1.12 #2 with the added condition, over ℝ. -/
theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads
    rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads, Heads.fresnelC],
    fun E hE => rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E) (SignSymmetryLaws.real
        E)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads]) hE)
      (root_half_pi_mul_root_two_div_pi_real E)⟩

/-- RUBI 4.1.12 #2 with the added condition, over ℂ. -/
theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads
    rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads, Heads.fresnelC],
    fun E hE => rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
        (SignSymmetryLaws.complex E)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate.heads, rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads]) hE)
      (root_half_pi_mul_root_two_div_pi_complex E)⟩

/-- RUBI 4.1.12 #24 with the added condition, in any interpretation with these laws. -/
theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (T : PositiveBasePowerLaws I P) (ci :
    IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDC : ∀ z, I.lt 0 z → z ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate.conditions rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate.body
        rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ci.head,
    ci.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hw : ∀ᶠ x in 𝓝 t, I.lt 0 (d * P.pow x n) :=
    hp.mono fun x h => T.mul _ _ ‹_› (T.even _ _ ‹_› h)
  have hD : ∀ᶠ x in 𝓝 t, d * P.pow x n ∈ DC := hw.mono fun x h => hDC _ h
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨G', hG, hG'⟩ := ci.deriv _ hD.self_of_nhds
  refine ((hG.comp t ((K.hasDerivAt_pow_div hp.self_of_nhds).const_mul d)).mul_const n⁻¹).congr_deriv ?_
  rw [← hG']
  field_simp

/-- RUBI 4.1.12 #24 with the added condition, over ℝ. -/
theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate.heads
    rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate.heads, rubi04_01_12Rule026CosOfXPowerOverXClosedForm.heads, Heads.cosIntegral],
    fun E hE => rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PositiveBasePowerLaws.real E)
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormNondegenerate.heads, rubi04_01_12Rule026CosOfXPowerOverXClosedForm.heads])))
      (fun _ h => h)⟩

end

end OSR.Rubi
