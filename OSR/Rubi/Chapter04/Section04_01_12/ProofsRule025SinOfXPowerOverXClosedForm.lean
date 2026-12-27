module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules025To026
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md)

`∫ sin(d xⁿ)/x dx = Si(d xⁿ)/n`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi04_01_12Rule025SinOfXPowerOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (hD : ∀ u, u ∈ D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule025SinOfXPowerOverXClosedForm.conditions rubi04_01_12Rule025SinOfXPowerOverXClosedForm.body rubi04_01_12Rule025SinOfXPowerOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule025SinOfXPowerOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom, hD,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v n := by tauto
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, ?_⟩
  obtain ⟨G', hG, hf⟩ := ic.deriv (d * P.pow t n) (hD _)
  have H := (hG.comp t ((K.hasDerivAt_pow_div hp.self_of_nhds).const_mul d)).mul_const n⁻¹
  refine H.congr_deriv ?_
  rw [← hf]
  have hn : n ≠ 0 := by tauto
  field_simp

theorem rubi04_01_12Rule025SinOfXPowerOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule025SinOfXPowerOverXClosedForm.heads rubi04_01_12Rule025SinOfXPowerOverXClosedForm .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi04_01_12Rule025SinOfXPowerOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE) (fun _ => trivial)⟩

theorem rubi04_01_12Rule025SinOfXPowerOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule025SinOfXPowerOverXClosedForm.heads rubi04_01_12Rule025SinOfXPowerOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_12Rule025SinOfXPowerOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE) (fun _ => trivial)⟩

end

end OSR.Rubi
