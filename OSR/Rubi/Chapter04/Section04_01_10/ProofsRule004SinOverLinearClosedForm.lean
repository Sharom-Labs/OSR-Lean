module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules004To007
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegralFunctionsAffine

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md)

`∫ sin(e + f x)/(c + d x) dx = Si(e + f x)/d` for `d e = c f`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi04_01_10Rule004SinOverLinearClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (hD : ∀ u, u ∈ D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_10Rule004SinOverLinearClosedForm.conditions rubi04_01_10Rule004SinOverLinearClosedForm.body rubi04_01_10Rule004SinOverLinearClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_01_10Rule004SinOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ic.head, ic.dom, hD,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h, hf, hd⟩ := hcs
  have hu : c + d * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  have e1 : (c + d * t) * f = d * (e + f * t) := by linear_combination -h
  have hw : e + f * t ≠ 0 := right_ne_zero_of_mul (e1 ▸ mul_ne_zero hu hf)
  refine ⟨by tauto, ((ic.hasDerivAt_affine_of_ne_zero (hD _) hw).mul_const d⁻¹).congr_deriv ?_⟩
  have e2 : (e + f * t)⁻¹ * f * d⁻¹ = (c + d * t)⁻¹ := eq_inv_of_mul_eq_one_left (by
    field_simp
    linear_combination e1)
  rw [← e2]
  ring

theorem rubi04_01_10Rule004SinOverLinearClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule004SinOverLinearClosedForm.heads rubi04_01_10Rule004SinOverLinearClosedForm .real :=
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_real, fun E hE => rubi04_01_10Rule004SinOverLinearClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_real hE) fun _ => trivial⟩

theorem rubi04_01_10Rule004SinOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule004SinOverLinearClosedForm.heads rubi04_01_10Rule004SinOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.sinIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_10Rule004SinOverLinearClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_04.sinIntegral_derivativeLaws_complex hE) fun _ => trivial⟩

end

end OSR.Rubi
