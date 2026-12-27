module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules019To020
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md)

`CoshIntegral[d x^n]`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Chi : 𝕜 → 𝕜} {DC : Set 𝕜}

/-- RUBI 6.1.12 #18 with the added condition, in any interpretation with these laws. -/
theorem rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (T : PositiveBasePowerLaws I P) (chi :
    IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDC : ∀ z, I.lt 0 z → z ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate.conditions rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate.body
        rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, chi.head,
    chi.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hw : ∀ᶠ x in 𝓝 t, I.lt 0 (d * P.pow x n) :=
    hp.mono fun x h => T.mul _ _ ‹_› (T.even _ _ ‹_› h)
  have hD : ∀ᶠ x in 𝓝 t, d * P.pow x n ∈ DC := hw.mono fun x h => hDC _ h
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨G', hG, hG'⟩ := chi.deriv _ hD.self_of_nhds
  refine ((hG.comp t ((K.hasDerivAt_pow_div hp.self_of_nhds).const_mul d)).mul_const n⁻¹).congr_deriv ?_
  rw [← hG']
  field_simp

/-- RUBI 6.1.12 #18 with the added condition, over ℝ. -/
theorem rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate.heads
    rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate.heads, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads, Heads.coshIntegral],
    fun E hE => rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PositiveBasePowerLaws.real E)
      (Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormNondegenerate.heads, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads])))
      (fun _ h => h)⟩

end

end OSR.Rubi
