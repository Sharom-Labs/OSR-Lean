module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_09.Lemmas
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: `1/(x (d + d ProductLog[a x]))` over ℝ on both sides of 0 (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(ProductLog[a x])`, which over ℝ has a value for `a x > 0` only. With
`ln|ProductLog[a x]|` the formula holds wherever the integrand has a value: `a x > -1/e`, `x ≠ 0`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm` over ℝ with `ln|ProductLog[a x]|` instead of `ln(ProductLog[a x])`: it holds on both sides
of 0. -/
def rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected : CalculusRule := {rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm with
  id := rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.id ++ "Corrected"
  result := (.app2 .mul (.app1 .ln (.app1 .abs (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.pow (.var "d") (.int (-1))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected.heads : List HeadSemantics := [OSR.Heads.productLog]

theorem rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected.heads rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected .real := by
  refine ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.real hE
  have hd := ne_zero_of_conditionHoldsWithPowers hcs "d" (by simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected, rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm])
  have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected, rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm])
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ -Real.exp (-1) < env "a" * v := hF.mono fun v hv => by
    simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected, rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
      K.pow_neg_one] at hv
    refine ⟨?_, hv.1⟩
    rcases hv.2 with h | h
    · exact h.1
    · exact left_ne_zero_of_mul (K.ne_zero _ _ h)
  obtain ⟨ht, hD⟩ := hx.self_of_nhds
  have hW : ∀ v, v ≠ 0 ∧ -Real.exp (-1) < env "a" * v → Heads.realProductLog (env "a" * v) ≠ 0 :=
    fun v hv => wc.ne_zero _ hv.2 (mul_ne_zero ha hv.1)
  have h1 := wc.one_add_ne _ hD
  refine ⟨hx.mono fun v hv => ?_, ?_⟩
  · simpa [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected, rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, hd, hv.2,
      abs_defined_real, ln_defined_abs_real] using hW v hv
  · have h2 := ((Real.hasDerivAt_log (hW t ⟨ht, hD⟩)).comp t ((wc.deriv _ hD (hW t ⟨ht, hD⟩)).comp t
      ((hasDerivAt_id' t).const_mul (env "a")))).mul_const (env "d")⁻¹
    have hWt := hW t ⟨ht, hD⟩
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected, rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, evalWithPowers, evalArgumentsWithPowers, wc.head, K.pow_neg_one,
        Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
        Int.cast_one, Int.cast_neg]
      have h3 : env "d" + env "d" * Heads.realProductLog (env "a" * t) ≠ 0 := by
        rw [show env "d" + env "d" * Heads.realProductLog (env "a" * t) =
          env "d" * (1 + Heads.realProductLog (env "a" * t)) by ring]
        exact mul_ne_zero hd h1
      field_simp
    · simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedFormCorrected, rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, evalWithPowers, evalArgumentsWithPowers, wc.head, K.pow_neg_one, ln_abs_real]

end

end OSR.Rubi
