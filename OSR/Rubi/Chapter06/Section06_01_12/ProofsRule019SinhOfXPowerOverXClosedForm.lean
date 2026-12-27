module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules019To020
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md)

`∫ sinh(d xⁿ)/x dx = Shi(d xⁿ)/n`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi06_01_12Rule019SinhOfXPowerOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hD : ∀ u, u ∈ D) (fd : ∀ u, I.fnDefined .sinh u) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_01_12Rule019SinhOfXPowerOverXClosedForm.conditions rubi06_01_12Rule019SinhOfXPowerOverXClosedForm.body rubi06_01_12Rule019SinhOfXPowerOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_01_12Rule019SinhOfXPowerOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom, hD,
    K.pow_neg_one, fd] at hcs hF ⊢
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

theorem rubi06_01_12Rule019SinhOfXPowerOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule019SinhOfXPowerOverXClosedForm.heads rubi06_01_12Rule019SinhOfXPowerOverXClosedForm .real :=
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_real, fun E hE => rubi06_01_12Rule019SinhOfXPowerOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_real hE) (fun _ => trivial) (fun _ => trivial)⟩

theorem rubi06_01_12Rule019SinhOfXPowerOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule019SinhOfXPowerOverXClosedForm.heads rubi06_01_12Rule019SinhOfXPowerOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.sinhIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi06_01_12Rule019SinhOfXPowerOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_05.sinhIntegral_derivativeLaws_complex hE) (fun _ => trivial) (fun _ => trivial)⟩

end

end OSR.Rubi
