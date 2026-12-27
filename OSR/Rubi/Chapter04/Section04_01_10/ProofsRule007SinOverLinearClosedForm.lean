module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules004To007
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.AbsoluteRatios

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the absolute value of the argument of the real cosine integral. -/
def rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm : CalculusRule := { rubi04_01_10Rule007SinOverLinearClosedForm with
  id := "integration.rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app1 .abs (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "f") (.var "x"))))])) (.pow (.var "d") (.int (-1))))
  description := "RUBI 4.1.10 #7, with an absolute value" }

/-- The same registered heads as the original closed form. -/
noncomputable def rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm.heads : List HeadSemantics := rubi04_01_10Rule007SinOverLinearClosedForm.heads

set_option maxHeartbeats 400000 in
/-- Instance: `c = 0`, `d = f = 1` and `e = π/2`, near `x = −1`. -/
theorem rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm.heads rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm .real := by
  refine ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm.conditions rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm.body rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm.result
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have ci := Section08_04.cosIntegral_derivativeLaws_real hE
  simp [rubi04_01_10Rule007SinOverLinearClosedFormAbsoluteValueForm, rubi04_01_10Rule007SinOverLinearClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ci.head, ci.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, f0, d0⟩ := hcs
  have w0 : c + d * t ≠ 0 := hF.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  set w : ℝ → ℝ := fun x => e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) + f * x with hw
  have h2 : w t * d = f * (c + d * t) := by rw [hw]; linear_combination (norm := (field_simp; ring)) h1
  have hwt : w t ≠ 0 := fun h => mul_ne_zero f0 w0 (by rw [← h2, h, zero_mul])
  have hA : HasDerivAt w f t := (((hasDerivAt_id' t).const_mul f).const_add (e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹))).congr_deriv (mul_one f)
  obtain ⟨σ, hσ, hs⟩ := exists_sign_eventually_abs_eq_mul hA.continuousAt hwt
  obtain ⟨G', hG, hg⟩ := ci.deriv |w t| (abs_pos.2 hwt)
  have hB : HasDerivAt (fun x => |w x|) (σ * f) t := (hA.const_mul σ).congr_of_eventuallyEq (hs.mono fun x hx => hx.2)
  have hC' := HasDerivAt.comp t hG hB
  have e1 : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) = Real.cos |w t| := by
    rw [Real.cos_abs]
    show Real.sin (e + f * t) = Real.cos (e + -(Real.pi * 2⁻¹) + f * t)
    rw [show e + -(Real.pi * 2⁻¹) + f * t = e + f * t - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  refine ⟨⟨⟨.of_forall fun _ => trivial, hs.mono fun x hx => abs_pos.2 hx.1⟩, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  rw [e1, ← show G' * |w t| = Real.cos |w t| from hg, hs.self_of_nhds.2]
  linear_combination (norm := (field_simp; ring)) (-G' * σ / (d * (c + d * t))) * h2

end OSR.Rubi

end
