module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.PowersOfSquares

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
product logarithm (`ProductLogarithmDerivativeLaws`); the statements over ℝ and over ℂ are its two instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_09Rule029XPowerOverLinearInProductLogReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (oc : StrictOrderLaws I) (neg : I.lt (-1) 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule029XPowerOverLinearInProductLogReduction.conditions
      rubi08_09Rule029XPowerOverLinearInProductLogReduction.body rubi08_09Rule029XPowerOverLinearInProductLogReduction.result
      rubi08_09Rule029XPowerOverLinearInProductLogReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule029XPowerOverLinearInProductLogReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  obtain ⟨hm, -, ha⟩ := hcs
  obtain ⟨hM, hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hWx : ∀ᶠ x in 𝓝 t, ¬W (a * x) = 0 := by
    filter_upwards [hM, hD] with x h1 h2
    exact wc.ne_zero _ h2 (mul_ne_zero ha (K.ne_zero _ _ h1))
  have hW := hWx.self_of_nhds
  have ht := K.ne_zero _ _ hM.self_of_nhds
  have hm1 : m + 1 ≠ 0 := fun h =>
    oc.ne _ _ (oc.trans _ _ _ neg hm) (by linear_combination -h)
  have hR : ∀ᶠ x in 𝓝 t, ¬W (a * x) = 0 ∧ ¬d + d * W (a * x) = 0 ∨
      P.powDefined (W (a * x) * (d + d * W (a * x))) (-1) := by
    filter_upwards [hWx, hQ] with x h1 h2
    exact Or.inl ⟨h1, K.ne_zero_of_ne_zero_or_powDefined_neg_one h2⟩
  have hR' : ∀ᶠ x in 𝓝 t, (¬d = 0 ∧ ¬m + 1 = 0) ∧ ¬W (a * x) = 0 ∨
      P.powDefined (d * (m + 1) * W (a * x)) (-1) := hWx.mono fun x h => Or.inl ⟨⟨hd, hm1⟩, h⟩
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hw := (wc.deriv _ hD.self_of_nhds hW).comp t ((hasDerivAt_id t).const_mul a)
  have H := (((K.hasDerivAt_pow_div hM1.self_of_nhds).fun_mul (hw.fun_inv hW)).mul_const
    (d * (m + 1))⁻¹).fun_add (hΦ.const_mul (-(m * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Function.comp, id, mul_inv]; ring)
  simp only [Function.comp, id]
  rw [K.pow_add_one m ht]
  generalize W (a * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule029XPowerOverLinearInProductLogReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule029XPowerOverLinearInProductLogReduction.heads rubi08_09Rule029XPowerOverLinearInProductLogReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule029XPowerOverLinearInProductLogReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Section08_09.strictOrderLaws_realWithHeads E)
    (by simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real])⟩

theorem rubi08_09Rule029XPowerOverLinearInProductLogReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule029XPowerOverLinearInProductLogReduction.heads rubi08_09Rule029XPowerOverLinearInProductLogReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule029XPowerOverLinearInProductLogReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (Section08_09.strictOrderLaws_complexWithHeads E)
    (by simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex])⟩

theorem rubi08_09Rule031XPowerOverLinearInProductLogReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule031XPowerOverLinearInProductLogReduction.conditions
      rubi08_09Rule031XPowerOverLinearInProductLogReduction.body rubi08_09Rule031XPowerOverLinearInProductLogReduction.result
      rubi08_09Rule031XPowerOverLinearInProductLogReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule031XPowerOverLinearInProductLogReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  obtain ⟨hm, -⟩ := hcs
  obtain ⟨hM, hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => oc.ne _ _ hm (by linear_combination h)
  have ht := K.ne_zero _ _ hM.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((K.hasDerivAt_pow_div hM1.self_of_nhds).mul_const (d * (m + 1))⁻¹).fun_add hΦ.fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one m ht]
  generalize W (a * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule031XPowerOverLinearInProductLogReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule031XPowerOverLinearInProductLogReduction.heads rubi08_09Rule031XPowerOverLinearInProductLogReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule031XPowerOverLinearInProductLogReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Section08_09.strictOrderLaws_realWithHeads E)⟩

theorem rubi08_09Rule031XPowerOverLinearInProductLogReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule031XPowerOverLinearInProductLogReduction.heads rubi08_09Rule031XPowerOverLinearInProductLogReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule031XPowerOverLinearInProductLogReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (Section08_09.strictOrderLaws_complexWithHeads E)⟩

theorem rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm.conditions
      rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm.body rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hn, hp, -⟩ := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW : d + d * W (a * P.pow t n) ≠ 0 :=
    hQ.self_of_nhds.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_pow_monomial K hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (d * n * p)⁻¹
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp

theorem rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.conditions
      rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.body rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, hmn, -⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP1.self_of_nhds).mul_const (c * (d * (m + 1))⁻¹)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [show (p + -1) * n = -(m + 1) by linear_combination hmn, K.pow_add_neg_one p hcW]
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.conditions
      rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.body rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.result
      rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, -⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP1.self_of_nhds).mul_const (c * (d * (m + 1))⁻¹)).fun_add
    (hΦ.const_mul (-(c * (m + n * (p + -1) + 1) * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_neg_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.conditions
      rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.body rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.result
      rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hn, hlt⟩, -⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + n * p + 1 ≠ 0 := by
    replace hn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn
    intro h
    refine oc.ne _ _ hlt ?_
    field_simp
    linear_combination h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (d * (m + n * p + 1))⁻¹).fun_add
    (hΦ.const_mul (-(m + 1) * (c * (m + n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : m + n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Section08_09.strictOrderLaws_realWithHeads E)⟩

theorem rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (Section08_09.strictOrderLaws_complexWithHeads E)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm_holds_of_laws [CharZero 𝕜] {W : 𝕜 → 𝕜} {D : Set 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D)
    (hln : ∀ z, Off z → I.lnDefined z ∧ z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.conditions (undefinedOnBranchCutsOf rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.body
      [.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])]) rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.result := by
  refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf hP fun env hcs t hF => ?_
  have hd := ne_zero_of_conditionHoldsWithPowers hcs "d" (by simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm])
  have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm])
  have hx : ∀ᶠ v in 𝓝 t, env "a" * v ∈ D ∧ Off (W (env "a" * v)) := hF.mono fun v hv => by
    simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom] using
      hv.2 _ (List.mem_singleton.2 rfl)
  obtain ⟨hD, hO⟩ := hx.self_of_nhds
  obtain ⟨-, hW, hl⟩ := hln _ hO
  have h1 := wc.one_add_ne _ hD
  have ht : t ≠ 0 := right_ne_zero_of_mul (wc.arg_ne _ hD hW)
  refine ⟨hx.mono fun v hv => ?_, ?_⟩
  · simpa [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, hd, hv.1] using
      (hln _ hv.2).1
  · have h2 := (hl.comp t ((wc.deriv _ hD hW).comp t ((hasDerivAt_id' t).const_mul
      (env "a")))).mul_const (env "d")⁻¹
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, evalWithPowers, evalArgumentsWithPowers, wc.head, K.pow_neg_one, Function.update_self, ne_eq,
        String.reduceEq, not_false_eq_true, Function.update_of_ne, Int.cast_one, Int.cast_neg]
      have h3 : env "d" + env "d" * W (env "a" * t) ≠ 0 := by
        rw [show env "d" + env "d" * W (env "a" * t) = env "d" * (1 + W (env "a" * t)) by ring]
        exact mul_ne_zero hd h1
      field_simp
    · simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, evalWithPowers, evalArgumentsWithPowers, wc.head, K.pow_neg_one]

theorem rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm_branch_cuts_cover_real (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real [Heads.productLog]) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.conditions rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.body
      [.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])] := by
  intro env hcs _
  have wc := Section08_09.ProductLogarithmDerivativeLaws.real hE
  have hd := ne_zero_of_conditionHoldsWithPowers hcs "d" (by simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm])
  have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm])
  have h1 : ∀ᶠ v in 𝓝 (env "a")⁻¹, 0 < env "a" * v :=
    ((continuous_const.mul continuous_id).tendsto _).eventually
      (lt_mem_nhds (by simp [ha]))
  refine ⟨_, h1.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ?_⟩
  have hD : -Real.exp (-1) < env "a" * v := by linarith [Real.exp_pos (-1)]
  have hW : 0 < Heads.realProductLog (env "a" * v) := by
    have h2 := Heads.realProductLog_mul_exp hD
    exact pos_of_mul_pos_left (h2 ▸ hv) (Real.exp_pos _).le
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hv.ne'
  have h3 : env "d" + env "d" * Heads.realProductLog (env "a" * v) ≠ 0 := by
    rw [show env "d" + env "d" * Heads.realProductLog (env "a" * v) =
      env "d" * (1 + Heads.realProductLog (env "a" * v)) by ring]
    exact mul_ne_zero hd (by linarith)
  constructor
  · simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, hD, hv0, h3]
  · simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, hD] using hW

theorem rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.heads rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => ⟨rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm_branch_cuts_cover_real E hE, rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm_holds_of_laws pow_half_defined_iff_pos_real
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    fun _ hz => ⟨hz, hz.ne', Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.heads rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => ⟨branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have wc := Section08_09.ProductLogarithmDerivativeLaws.complex hE
      have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm])
      have hD : ∀ᶠ v in 𝓝 t, env "a" * v ∈ Heads.productLogPlane :=
        (hF (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])) (by decide)).mono fun v hv => by
          simpa [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.dom] using hv
      have h0 : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
        rcases eq_or_ne t 0 with rfl | h
        · exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
      refine ⟨fun v => Heads.complexProductLog (env "a" * v) / (env "a" * v *
        (1 + Heads.complexProductLog (env "a" * v))) * (env "a" * 1), ?_⟩
      filter_upwards [nhdsWithin_le_nhds hD, h0] with v hv hv0
      have hz := mul_ne_zero ha hv0
      have hW := wc.ne_zero _ hv hz
      refine ⟨((wc.deriv _ hv hW).comp v ((hasDerivAt_id' v).const_mul
        (env "a"))).congr_of_eventuallyEq (.of_forall fun u => ?_), ?_⟩
      · simp [rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm, evalWithPowers, evalArgumentsWithPowers, wc.head]
      · exact mul_ne_zero (div_ne_zero hW (mul_ne_zero hz (wc.one_add_ne _ hv))) (by simpa using ha),
    rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm_holds_of_laws complex_power_half_defined_iff_mem_slitPlane (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
      fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero hz,
        Complex.hasDerivAt_log hz⟩⟩⟩

end

end OSR.Rubi
