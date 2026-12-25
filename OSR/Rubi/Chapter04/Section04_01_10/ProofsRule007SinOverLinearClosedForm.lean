module

public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules004To007
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The cosine-integral closed form on the positive real argument domain. -/
def rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument : CalculusRule := { rubi04_01_10Rule007SinOverLinearClosedForm with
  id := "integration.rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument"
  offCutReal := [(.app2 .add (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "f") (.var "x")))]
  description := "RUBI 4.1.10 #7, where the CosIntegral argument is positive" }

/-- The same registered heads as the original closed form. -/
noncomputable def rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.heads : List HeadSemantics := rubi04_01_10Rule007SinOverLinearClosedForm.heads

set_option maxHeartbeats 400000 in
private theorem rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument_branch_cuts_leave_a_point_real (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.conditions rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.body rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.offCutReal := by
  intro env hc _
  have L := InterpretationLaws.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have h := L.allConditionsHold_of_conditions hc
  simp only [rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument] at h
  slope_values [rubi04_01_10Rule007SinOverLinearClosedForm] at h
  set b : ℝ := env "e" + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) with hb
  have f0 : env "f" ≠ 0 := h.2.1
  have d0 : env "d" ≠ 0 := h.2.2
  set t : ℝ := (1 - b) * (env "f")⁻¹ with ht
  have h1 : b + env "f" * t = 1 := by rw [ht]; field_simp; ring
  have hrel (w : ℝ) : (b + env "f" * w) * env "d" = env "f" * (env "c" + env "d" * w) := by
    rw [hb]; linear_combination (norm := (field_simp; ring)) h.1
  have hp : ∀ᶠ w : ℝ in 𝓝 t, 0 < b + env "f" * w :=
    continuousAt_const.eventually_lt (show ContinuousAt (fun w : ℝ => b + env "f" * w) t by fun_prop)
      (by rw [h1]; exact zero_lt_one)
  have hm : (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1 : ℝ) = some (-1) := by
    simp
  refine ⟨t, hp.mono fun w hw => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · have hz : env "c" + env "d" * w ≠ 0 := fun he => by
      have H := hrel w; rw [he, mul_zero] at H
      exact mul_ne_zero hw.ne' d0 H
    simp only [rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument]
    slope_values [rubi04_01_10Rule007SinOverLinearClosedForm]
    exact .inl ⟨-1, hm, fun _ => hz⟩
  · intro q hq
    obtain rfl := List.mem_singleton.1 hq
    slope_values [rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument]
    refine ⟨.inl ⟨-1, hm⟩, ?_⟩
    simpa [hb, K.pow_neg_one] using hw

set_option maxHeartbeats 400000 in
/-- Instance: `c = 0`, `d = f = 1` and `e = π/2`, near `x = 1`. -/
theorem rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.heads rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument .real := by
  refine ⟨Section08_04.cosIntegral_allHeadsHaveMeaning_real, fun E hE => ⟨rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument_branch_cuts_leave_a_point_real E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.conditions (undefinedOnBranchCutsOf rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.body rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.offCutReal) rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.realWithHeads E
  have ci := Section08_04.cosIntegral_derivativeLaws_real (hE)
  simp [rubi04_01_10Rule007SinOverLinearClosedFormPositiveIntegralArgument, rubi04_01_10Rule007SinOverLinearClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ci.head, ci.dom, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, f0, d0⟩ := hcs
  have hz := hC.self_of_nhds
  have w0 : c + d * t ≠ 0 := hF.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hz
  have hA : HasDerivAt (fun x => e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) + f * x) _ t := ((hasDerivAt_id' t).const_mul f).const_add (e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹))
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) + f * x) t) from hG) hA
  refine ⟨⟨hC, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  have e1 : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) = Real.cos (e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) + f * t) := by
    show Real.sin (e + f * t) = Real.cos (e + -(Real.pi * 2⁻¹) + f * t)
    rw [show e + -(Real.pi * 2⁻¹) + f * t = e + f * t - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 : (e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) + f * t) * d = f * (c + d * t) := by linear_combination (norm := (field_simp; ring)) h1
  rw [e1, ← show G' * (e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) + f * t) = Real.cos (e + -((FieldInterpretation.real.withHeadInterpretation E).pi * 2⁻¹) + f * t) from hg]
  linear_combination (norm := (field_simp; ring)) (-G' / (d * (c + d * t))) * h2

end OSR.Rubi

end
