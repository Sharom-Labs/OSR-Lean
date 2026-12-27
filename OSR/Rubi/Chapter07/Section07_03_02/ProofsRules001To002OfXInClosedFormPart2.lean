module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules001To002
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter07.Section07_03_02.ProofsRules001To002OfXInClosedForm
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: `arctanh(c x)/x` over ℝ on both sides of 0 (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(x)`, which over ℝ has a value for `x > 0` only. With `ln|x|` the formula
holds at every `x ≠ 0` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi07_03_02Rule001LinearInArctanhOverXClosedForm` over ℝ with `ln|x|` instead of `ln(x)`: it holds on both sides of 0. -/
def rubi07_03_02Rule001LinearInArctanhOverXClosedFormCorrected : CalculusRule := {rubi07_03_02Rule001LinearInArctanhOverXClosedForm with
  id := rubi07_03_02Rule001LinearInArctanhOverXClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))])))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rubi07_03_02Rule001LinearInArctanhOverXClosedFormCorrected.heads : List HeadSemantics := [OSR.Heads.polyLog]

theorem rubi07_03_02Rule001LinearInArctanhOverXClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule001LinearInArctanhOverXClosedFormCorrected.heads rubi07_03_02Rule001LinearInArctanhOverXClosedFormCorrected .real := by
  refine ⟨polyLog_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have pl := PolyLogDerivativeLaws.real hE
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule001LinearInArctanhOverXClosedFormCorrected, rubi07_03_02Rule001LinearInArctanhOverXClosedForm])
  simp [rubi07_03_02Rule001LinearInArctanhOverXClosedFormCorrected, rubi07_03_02Rule001LinearInArctanhOverXClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom,
    K.pow_neg_one, abs_defined_real, ln_abs_real, ln_defined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨ha, hx1⟩ := hF
  have hx := hx1.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have hx0 := hx.self_of_nhds
  have hu : HasDerivAt (fun v => c * v) (1 * (c * t / t)) t := by
    refine ((hasDerivAt_id' t).const_mul c).congr_deriv ?_
    field_simp
  have hm := ha.mono fun v hv => Section07_03_02.arctanh_eq_half_ln_sub_ln_real E _ hv
  have H := Section07_03_02.hasDerivAt_ln_add_polyLog_two_arctanh pl (Section07_03_02.arctanh_eq_half_ln_sub_ln_real E) (a := a) (b := b) (by norm_num) hx0
    (by simp [hc, hx0]) hu ha.self_of_nhds ((Real.hasDerivAt_log hx0).const_mul a)
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · exact ⟨⟨hx, m2⟩, m1⟩
  · ring
  · simp only [mul_inv_rev, neg_mul, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    ring

/-- `rubi07_03_02Rule002LinearInArccothOverXClosedForm` over ℝ with `ln|x|` instead of `ln(x)`: it holds on both sides of 0. -/
def rubi07_03_02Rule002LinearInArccothOverXClosedFormCorrected : CalculusRule := {rubi07_03_02Rule002LinearInArccothOverXClosedForm with
  id := rubi07_03_02Rule002LinearInArccothOverXClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))]))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rubi07_03_02Rule002LinearInArccothOverXClosedFormCorrected.heads : List HeadSemantics := [OSR.Heads.polyLog]

theorem rubi07_03_02Rule002LinearInArccothOverXClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule002LinearInArccothOverXClosedFormCorrected.heads rubi07_03_02Rule002LinearInArccothOverXClosedFormCorrected .real := by
  refine ⟨polyLog_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have pl := PolyLogDerivativeLaws.real hE
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule002LinearInArccothOverXClosedFormCorrected, rubi07_03_02Rule002LinearInArccothOverXClosedForm])
  simp [rubi07_03_02Rule002LinearInArccothOverXClosedFormCorrected, rubi07_03_02Rule002LinearInArccothOverXClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom,
    K.pow_neg_one, abs_defined_real, ln_abs_real, ln_defined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨hv1, ha⟩, hx1⟩ := hF
  have hx := hx1.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have hx0 := hx.self_of_nhds
  have ha : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh ((c * v)⁻¹) := by
    simpa only [mul_inv_rev] using ha
  have hu : HasDerivAt (fun v => (c * v)⁻¹) ((-1) * ((c * t)⁻¹ / t)) t := by
    refine (((hasDerivAt_id' t).const_mul c).fun_inv (mul_ne_zero hc hx0)).congr_deriv ?_
    field_simp
  have hm := ha.mono fun v hv => Section07_03_02.arctanh_eq_half_ln_sub_ln_real E _ hv
  have H := Section07_03_02.hasDerivAt_ln_add_polyLog_two_arctanh pl (Section07_03_02.arctanh_eq_half_ln_sub_ln_real E) (a := a) (b := -b) (by norm_num) hx0
    (by simp [hc, hx0]) hu ha.self_of_nhds ((Real.hasDerivAt_log hx0).const_mul a)
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [mul_inv_rev] at m1 m2
    exact ⟨⟨hx, hv1, m2⟩, hv1, m1⟩
  · ring_nf
  · simp only [mul_inv_rev, neg_mul, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    ring

end

end OSR.Rubi
