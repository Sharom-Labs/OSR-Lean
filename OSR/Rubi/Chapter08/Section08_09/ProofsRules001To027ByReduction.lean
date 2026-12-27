module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_09.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Toolkit.ErrorFunctions
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
product logarithm (`ProductLogarithmDerivativeLaws`); the statements over ℝ and over ℂ are its two instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_09Rule001PowerOfProductLogOfLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule001PowerOfProductLogOfLinearReduction.conditions
      rubi08_09Rule001PowerOfProductLogOfLinearReduction.body rubi08_09Rule001PowerOfProductLogOfLinearReduction.result
      rubi08_09Rule001PowerOfProductLogOfLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule001PowerOfProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, -, hb⟩ := hcs
  obtain ⟨hD, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hp1 : p + 1 ≠ 0 := fun h => oc.ne _ _ hp (by linear_combination h)
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a + b * x) = 0 ∨ P.powDefined (1 + W (a + b * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP.self_of_nhds).mul_const (b * (p + 1))⁻¹).fun_add
    (hΦ.const_mul (p * (c * (p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule001PowerOfProductLogOfLinearReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule001PowerOfProductLogOfLinearReduction.heads rubi08_09Rule001PowerOfProductLogOfLinearReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule001PowerOfProductLogOfLinearReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Section08_09.strictOrderLaws_realWithHeads E)⟩

theorem rubi08_09Rule001PowerOfProductLogOfLinearReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule001PowerOfProductLogOfLinearReduction.heads rubi08_09Rule001PowerOfProductLogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule001PowerOfProductLogOfLinearReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (Section08_09.strictOrderLaws_complexWithHeads E)⟩

theorem rubi08_09Rule002PowerOfProductLogOfLinearReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule002PowerOfProductLogOfLinearReduction.conditions
      rubi08_09Rule002PowerOfProductLogOfLinearReduction.body rubi08_09Rule002PowerOfProductLogOfLinearReduction.result
      rubi08_09Rule002PowerOfProductLogOfLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule002PowerOfProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hb := hcs
  obtain ⟨hD, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a + b * x) = 0 ∨ P.powDefined (1 + W (a + b * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP.self_of_nhds).mul_const b⁻¹).fun_add (hΦ.const_mul (-p))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule002PowerOfProductLogOfLinearReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule002PowerOfProductLogOfLinearReduction.heads rubi08_09Rule002PowerOfProductLogOfLinearReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule002PowerOfProductLogOfLinearReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule002PowerOfProductLogOfLinearReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule002PowerOfProductLogOfLinearReduction.heads rubi08_09Rule002PowerOfProductLogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule002PowerOfProductLogOfLinearReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule004PowerOfProductLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule004PowerOfProductLogOfXPowerReduction.conditions
      rubi08_09Rule004PowerOfProductLogOfXPowerReduction.body rubi08_09Rule004PowerOfProductLogOfXPowerReduction.result
      rubi08_09Rule004PowerOfProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule004PowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨hN, hD⟩, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP.self_of_nhds).fun_add (hΦ.const_mul (-(n * p)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rubi08_09Rule004PowerOfProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule004PowerOfProductLogOfXPowerReduction.heads rubi08_09Rule004PowerOfProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule004PowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule004PowerOfProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule004PowerOfProductLogOfXPowerReduction.heads rubi08_09Rule004PowerOfProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule004PowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule005PowerOfProductLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule005PowerOfProductLogOfXPowerReduction.conditions
      rubi08_09Rule005PowerOfProductLogOfXPowerReduction.body rubi08_09Rule005PowerOfProductLogOfXPowerReduction.result
      rubi08_09Rule005PowerOfProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule005PowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨hN, hD⟩, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  have hnp : n * p + 1 ≠ 0 := by
    intro h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    rcases hcs.2.2.2 with h' | ⟨h2, h'⟩
    · exact hn (by linear_combination h' - h)
    · exact mul_ne_zero hn (inv_ne_zero (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2)) (by linear_combination h' - h)
  clear hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP.self_of_nhds).mul_const (n * p + 1)⁻¹).fun_add
    (hΦ.const_mul (n * p * (c * (n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rubi08_09Rule005PowerOfProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule005PowerOfProductLogOfXPowerReduction.heads rubi08_09Rule005PowerOfProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule005PowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule005PowerOfProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule005PowerOfProductLogOfXPowerReduction.heads rubi08_09Rule005PowerOfProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule005PowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.conditions
      rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.body rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.result
      rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, -⟩ := hcs
  obtain ⟨hM, ⟨hN, hD⟩, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (m + 1)⁻¹).fun_add
    (hΦ.const_mul (-(n * p * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.heads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.heads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.conditions
      rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.body rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.result
      rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hM, ⟨hN, hD⟩, hP⟩ := hF
  have hm1 : m + n * p + 1 ≠ 0 := by
    intro h
    obtain ⟨-, -, -, -, -, h6, -, -, -, -, -, -, hn0, hp0⟩ := hcs
    have hk : p + (m + 1) * n⁻¹ = 0 := by field_simp; linear_combination h
    rw [hk] at h6
    rcases h6 with (h1 | ⟨-, j, hj⟩) | ⟨-, hlt⟩
    · exact mul_ne_zero hn0 hp0 (by linear_combination h - h1)
    · have h2 : (0 : 𝕜) + -2⁻¹ = j := (I.toInt?_eq _ _).1 hj
      have h3 : (2 * j : 𝕜) = -1 := by rw [← h2]; simp
      have h4 : 2 * j = -1 := by exact_mod_cast h3
      omega
    · exact oc.ne _ _ hlt rfl
  clear hcs
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (m + n * p + 1)⁻¹).fun_add
    (hΦ.const_mul (n * p * (c * (m + n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : m + n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.heads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE) (Section08_09.strictOrderLaws_realWithHeads E)⟩

theorem rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.heads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE) (Section08_09.strictOrderLaws_complexWithHeads E)⟩

theorem rubi08_09Rule009XPowerTimesProductLogPowerExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule009XPowerTimesProductLogPowerExpansion.conditions
      rubi08_09Rule009XPowerTimesProductLogPowerExpansion.body rubi08_09Rule009XPowerTimesProductLogPowerExpansion.result
      rubi08_09Rule009XPowerTimesProductLogPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule009XPowerTimesProductLogPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m at *
  obtain ⟨hM, hD, hf, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * x) = 0 ∨ P.powDefined (1 + W (a * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨Or.inl hc, ?_⟩⟩
  refine (hΦ.fun_add (hΨ.const_mul c⁻¹)).congr_deriv ?_
  rw [K.pow_add_one _ hcW]
  generalize W (a * t) = w at *
  field_simp

theorem rubi08_09Rule009XPowerTimesProductLogPowerExpansion_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule009XPowerTimesProductLogPowerExpansion.heads rubi08_09Rule009XPowerTimesProductLogPowerExpansion .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule009XPowerTimesProductLogPowerExpansion_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule009XPowerTimesProductLogPowerExpansion_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule009XPowerTimesProductLogPowerExpansion.heads rubi08_09Rule009XPowerTimesProductLogPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule009XPowerTimesProductLogPowerExpansion_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- RUBI 8.9 #11, corrected: the result is `e^{W(a+b x)}/(b d)`, which equals RUBI's `(a+b x)/(b d W(a+b x))`
where `W(a+b x) ≠ 0`; and `b ≠ 0` is appended. -/
def rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected : CalculusRule where
  id := "integration.rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app1 .exp (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1))))
  independent := ["d", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208052
  description := "RUBI 8.9 #11"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:11" "8 Special functions/8.9 Product logarithm function.m#11"

/-- The heads `rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected.heads : List HeadSemantics := rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.heads

/-- `hexp` and `hW` are the derivatives of the exponential and of the product logarithm. -/
theorem rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D)
    (hexp : ∀ u, HasDerivAt I.exp (I.exp u) u ∧ I.exp u ≠ 0)
    (hW : ∀ z ∈ D, HasDerivAt W (1 / (I.exp (W z) * (1 + W z))) z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected.conditions
      rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected.body
      rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected.result := by
  intro env hcs t hF
  simp [rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hD, hQ⟩ := hF
  have hq := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hq (by rw [h]; ring)
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have he := (hexp (W (a + b * t))).2
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have H := (hasDerivAt_fun_comp (f := fun v => W (a + b * v)) (hexp _).1
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (hW _ hD.self_of_nhds) hf)).mul_const (d⁻¹ * b⁻¹)
  refine H.congr_deriv ?_
  rw [show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring]
  field_simp

theorem rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected.heads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (fun u => ⟨Real.hasDerivAt_exp u, (Real.exp_pos u).ne'⟩)
    (fun _ hz => Heads.hasDerivAt_realProductLog hz)⟩

theorem rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected.heads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedFormCorrected_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (fun u => ⟨Complex.hasDerivAt_exp u, Complex.exp_ne_zero u⟩)
    (fun _ hz => Heads.hasDerivAt_complexProductLog hz)⟩

theorem rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm_not_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (h0 : D ∈ 𝓝 0)
    (hW : W 0 = 0) : ¬ AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.conditions
      rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.body rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.result := by
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then 0 else 1) 0 ?_ ?_ ?_
  · simp [rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [h0] with v hv
    simp [rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, hv, wc.one_add_ne v hv]
  · simp [rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, hW, h3]

/-- 8.9 #11 fails over `ℝ` at `a = 0`, `b = d = 1`, at `x = 0`: the integrand
`1/(1 + W(x))` is defined there, and the result `x/W(x)` is `0/0`. -/
theorem rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm_not_holds_real : ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.heads hsup
  exact rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm_not_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Ioi_mem_nhds (neg_lt_zero.2 (Real.exp_pos (-1)))) Section08_09.realProductLog_zero (h E hE)

/-- 8.9 #11 fails over `ℂ` at `a = 0`, `b = d = 1`, at `x = 0`: the integrand
`1/(1 + W(x))` is defined there, and the result `x/W(x)` is `0/0`. -/
theorem rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm_not_holds_complex : ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.heads hsup
  exact rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm_not_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (((isOpen_lt continuous_const Complex.continuous_re).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)).mem_nhds Section08_09.zero_mem_productLogPlane) Section08_09.complexProductLog_zero (h E hE)

/-- RUBI 8.9 #12, corrected: the first term is `x / d`; RUBI has `d x`. -/
def rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected : CalculusRule where
  id := "integration.rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1)))))]
  independent := ["a", "b", "d"]
  priority := 208053
  description := "RUBI 8.9 #12"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:12" "8 Special functions/8.9 Product logarithm function.m#12"

/-- The heads `rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected.heads : List HeadSemantics := rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads

theorem rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected.conditions
      rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected.body rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected.result
      rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  refine ⟨by tauto, fun Φ hΦ => ⟨Or.inl hd, ?_⟩⟩
  refine (((hasDerivAt_id' t).mul_const d⁻¹).fun_add hΦ.fun_neg).congr_deriv ?_
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected.heads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected.heads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReductionCorrected_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- `W / (d + d W)` is `1 / d - 1 / (d + d W)`, so the first term of the result is `x / d`; with
`d x` the derivative of the result is `2 - 1/4` where the integrand is `1/4`. -/
theorem rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction_not_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D)
    {z : 𝕜} (hz : D ∈ 𝓝 z)
    (hW : W z = 1) : ¬ ReductionHoldsForAllExponents I P "x" rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.conditions
      rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.body rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.result
      rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.integrals := by
  intro h
  have h4 : (2 : 𝕜) + 2 = 4 := by norm_num
  have hD : ∀ᶠ v in 𝓝 (0 : 𝕜), z + 2 * v ∈ D :=
    (by fun_prop : Continuous fun v : 𝕜 => z + 2 * v).continuousAt.eventually (by simpa using hz)
  have h := ((h (fun s => if s = "a" then z else 2) (by simp [rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]) 0
    (hD.mono fun v hv => by
      have hv' : (2 : 𝕜) + 2 * W (z + 2 * v) ≠ 0 := by
        rw [show (2 : 𝕜) + 2 * W (z + 2 * v) = 2 * (1 + W (z + 2 * v)) by ring]
        exact mul_ne_zero two_ne_zero (wc.one_add_ne _ hv)
      simp [rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, hv, hv'])).2
    (fun _ v => v * 4⁻¹) (by
      simpa [rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction, evalWithPowers, evalArgumentsWithPowers, wc.head, hW, h4, K.pow_neg_one] using
        (hasDerivAt_id (0 : 𝕜)).mul_const (4⁻¹ : 𝕜))).2
  simp [rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, hW, h4, K.pow_neg_one] at h
  have h' : HasDerivAt (fun v : 𝕜 => 2 * v + -(v * 4⁻¹)) (2 * 1 + -(1 * 4⁻¹)) 0 :=
    ((hasDerivAt_id' (0 : 𝕜)).const_mul 2).fun_add ((hasDerivAt_id' (0 : 𝕜)).mul_const _).fun_neg
  have := h.unique h'
  norm_num at this

/-- 8.9 #12 fails over `ℝ` at `a = e` and `b = d = 2`, at `x = 0`: the integrand is `1/4` there,
and the derivative of the result is `2 - 1/4`.  RUBI's first term `d x` should be `x / d`. -/
theorem rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction_not_holds_real : ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads hsup
  exact rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction_not_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Ioi_mem_nhds Section08_09.exp_one_mem_productLog_domain_real)
    Section08_09.realProductLog_exp_one (h E hE)

/-- 8.9 #12 fails over `ℂ` at `a = e` and `b = d = 2`, at `x = 0`: the integrand is `1/4` there,
and the derivative of the result is `2 - 1/4`.  RUBI's first term `d x` should be `x / d`. -/
theorem rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction_not_holds_complex : ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads hsup
  exact rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction_not_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (((isOpen_lt continuous_const Complex.continuous_re).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)).mem_nhds Section08_09.exp_one_mem_productLogPlane)
    Section08_09.complexProductLog_exp_one (h E hE)

theorem rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.conditions
      rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.body rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.result
      rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨-, -, hb, -⟩ := hcs
  obtain ⟨⟨hD, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP1.self_of_nhds).mul_const (c * (b * d)⁻¹)).fun_add (hΦ.const_mul (-(c * p)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_neg_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.conditions
      rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.body rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.result
      rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨hp, -, hb, -⟩ := hcs
  obtain ⟨⟨hD, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hp1 : p + 1 ≠ 0 := fun h => oc.ne _ _ hp (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP.self_of_nhds).mul_const (b * d * (p + 1))⁻¹).fun_add
    (hΦ.const_mul (-(c * (p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Section08_09.strictOrderLaws_realWithHeads E)⟩

theorem rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (Section08_09.strictOrderLaws_complexWithHeads E)⟩

theorem rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.conditions
      rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.body rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hnp, -⟩ := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP1.self_of_nhds).mul_const (c * d⁻¹)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [mul_comm (p + -1) n, hnp, K.pow_add_neg_one p hcW]
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.conditions
      rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.body rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.result
      rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP1.self_of_nhds).mul_const (c * d⁻¹)).fun_add
    (hΦ.const_mul (-(c * (n * (p + -1) + 1))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

theorem rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.conditions
      rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.body rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.result
      rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨-, hnp, -⟩ := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  replace hnp := oc.ne _ _ hnp
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP.self_of_nhds).mul_const (d * (n * p + 1))⁻¹).fun_add
    (hΦ.const_mul (-(c * (n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)
    (Section08_09.strictOrderLaws_realWithHeads E)⟩

theorem rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)
    (Section08_09.strictOrderLaws_complexWithHeads E)⟩

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section08_09.root_pi_mul_real (E : HeadInterpretation ℝ) (u : ℝ) (h : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2) :
    (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((FieldInterpretation.real.withHeadInterpretation E).pi * u) 2 ∧
      (FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).pi * u) 2 =
        (FieldInterpretation.real.withHeadInterpretation E).root (FieldInterpretation.real.withHeadInterpretation E).pi 2 *
          (FieldInterpretation.real.withHeadInterpretation E).root u 2 :=
  ⟨⟨h.1, mul_nonneg Real.pi_pos.le h.2⟩, Real.sqrt_mul Real.pi_pos.le u⟩

theorem Section08_09.root_pi_mul_complex (E : HeadInterpretation ℂ) (u : ℂ) (h : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined u 2) :
    (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((FieldInterpretation.complex.withHeadInterpretation E).pi * u) 2 ∧
      (FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).pi * u) 2 =
        (FieldInterpretation.complex.withHeadInterpretation E).root (FieldInterpretation.complex.withHeadInterpretation E).pi 2 *
          (FieldInterpretation.complex.withHeadInterpretation E).root u 2 := by
  refine ⟨⟨h.1, h.2.imp (fun h => ?_) fun h => by rw [h, mul_zero]⟩, ?_⟩
  · change (Real.pi : ℂ) * u ∈ Complex.slitPlane
    rcases h with h | h
    · exact Or.inl (by simpa using mul_pos Real.pi_pos h)
    · exact Or.inr (by simpa [Real.pi_ne_zero] using h)
  · exact Complex.mul_cpow (by
      change (Real.pi : ℂ).arg + u.arg ∈ _
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, zero_add]; exact Complex.arg_mem_Ioc u) _

theorem rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_of_laws [CharZero 𝕜] {W : 𝕜 → 𝕜} {D : Set 𝕜}
    (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (rc : SquareRootLaws I)
    (pi_mul : ∀ u, I.rootDefined u 2 → I.rootDefined (I.pi * u) 2 ∧
      I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2)
    {erf erfi : 𝕜 → 𝕜} (ec : ErfDerivativeLaws I erf erfi)
    (hE : ∀ z, I.ext.head ⟨"rubi1", "Erfi"⟩ [z] = erfi z ∧ I.ext.headDefined ⟨"rubi1", "Erfi"⟩ [z]) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.conditions
      rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.body
      rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    K.pow_neg_one, (hE _).1, (hE _).2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hb, hcr, hcs⟩ := hcs
  obtain ⟨⟨⟨hD, hR⟩, -⟩, hQ⟩ := hF
  obtain ⟨hpr, hps⟩ := pi_mul _ hcr
  have hc2 := rc.sq _ hcr
  have hrd : I.root (c * W (a + b * t)) 2 * (d + d * W (a + b * t)) ≠ 0 :=
    hQ.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hr := left_ne_zero_of_mul hrd
  have hd : d ≠ 0 := fun h => right_ne_zero_of_mul hrd (by rw [h]; ring)
  have hr2 := rc.sq _ hR.self_of_nhds
  have hcW : c * W (a + b * t) ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hr
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hW
  have hexp := wc.mul_exp _ hD.self_of_nhds
  have hq := rc.pi_ne
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hw := hasDerivAt_fun_comp (f := fun v => a + b * v) (wc.deriv _ hD.self_of_nhds hW) hf
  have hu := (hasDerivAt_fun_comp (F := fun u => I.root u 2) (f := fun v => c * W (a + b * v))
    (rc.deriv _ hR.self_of_nhds hcW) (hw.const_mul c)).mul_const (I.root (c) 2)⁻¹
  have H := ((hasDerivAt_fun_comp (f := fun v => I.root (c * W (a + b * v)) 2 * (I.root (c) 2)⁻¹)
    (ec.erfi_deriv _) hu).const_mul (I.root I.pi 2 * I.root (c) 2)).mul_const (b * c * d)⁻¹
  rw [hps]
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  have harg : (I.root (c * W (a + b * t)) 2 * (I.root (c) 2)⁻¹) ^ 2 = W (a + b * t) := by
    rw [mul_pow, hr2, inv_pow, hc2]
    field_simp
  rw [harg]
  generalize I.exp (W (a + b * t)) = e at *
  generalize I.root (c * W (a + b * t)) 2 = r at *
  generalize I.root (c) 2 = s at *
  generalize I.root I.pi 2 = q at *
  generalize W (a + b * t) = w at *
  have hA : a + b * t = w * e := hexp.symm
  rw [hA] at hz ⊢
  have he := right_ne_zero_of_mul hz
  field_simp

theorem rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, Heads.erfi, Heads.productLog]

theorem rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, Heads.erfi, Heads.productLog]

theorem rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm .real := by
  refine ⟨rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  have h := hE Heads.erfi (by simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at h
  exact rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_09.ProductLogarithmDerivativeLaws.real fun g hg => hE g (by simp_all [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
    (SquareRootLaws.real E) (Section08_09.root_pi_mul_real E) (ErfDerivativeLaws.real E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm .complex := by
  refine ⟨rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  have h := hE Heads.erfi (by simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at h
  exact rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_09.ProductLogarithmDerivativeLaws.complex fun g hg => hE g (by simp_all [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
    (SquareRootLaws.complex E) (Section08_09.root_pi_mul_complex E) (ErfDerivativeLaws.complex E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

open OSR.Calculus in
/-- `rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.withConstantsOffCut with id := "integration.rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads

theorem rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads] <;> decide) rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_off_all_cuts

theorem rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_of_laws [CharZero 𝕜] {W : 𝕜 → 𝕜} {D : Set 𝕜}
    (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (rc : SquareRootLaws I)
    (pi_mul : ∀ u, I.rootDefined u 2 → I.rootDefined (I.pi * u) 2 ∧
      I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2)
    {erf erfi : 𝕜 → 𝕜} (ec : ErfDerivativeLaws I erf erfi)
    (hE : ∀ z, I.ext.head ⟨"rubi1", "Erf"⟩ [z] = erf z ∧ I.ext.headDefined ⟨"rubi1", "Erf"⟩ [z]) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.conditions
      rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.body
      rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    K.pow_neg_one, (hE _).1, (hE _).2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hb, hcr, hcs⟩ := hcs
  obtain ⟨⟨⟨hD, hR⟩, -⟩, hQ⟩ := hF
  obtain ⟨hpr, hps⟩ := pi_mul _ hcr
  rw [mul_neg] at hpr hps
  have hc2 := rc.sq _ hcr
  have hrd : I.root (c * W (a + b * t)) 2 * (d + d * W (a + b * t)) ≠ 0 :=
    hQ.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hr := left_ne_zero_of_mul hrd
  have hd : d ≠ 0 := fun h => right_ne_zero_of_mul hrd (by rw [h]; ring)
  have hr2 := rc.sq _ hR.self_of_nhds
  have hcW : c * W (a + b * t) ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hr
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hW
  have hexp := wc.mul_exp _ hD.self_of_nhds
  have hq := rc.pi_ne
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hw := hasDerivAt_fun_comp (f := fun v => a + b * v) (wc.deriv _ hD.self_of_nhds hW) hf
  have hu := (hasDerivAt_fun_comp (F := fun u => I.root u 2) (f := fun v => c * W (a + b * v))
    (rc.deriv _ hR.self_of_nhds hcW) (hw.const_mul c)).mul_const (I.root (-c) 2)⁻¹
  have H := ((hasDerivAt_fun_comp (f := fun v => I.root (c * W (a + b * v)) 2 * (I.root (-c) 2)⁻¹)
    (ec.erf_deriv _) hu).const_mul (I.root I.pi 2 * I.root (-c) 2)).mul_const (b * c * d)⁻¹
  rw [hps]
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  have harg : -(I.root (c * W (a + b * t)) 2 * (I.root (-c) 2)⁻¹) ^ 2 = W (a + b * t) := by
    rw [mul_pow, hr2, inv_pow, hc2]
    field_simp
  rw [harg]
  generalize I.exp (W (a + b * t)) = e at *
  generalize I.root (c * W (a + b * t)) 2 = r at *
  generalize I.root (-c) 2 = s at *
  generalize I.root I.pi 2 = q at *
  generalize W (a + b * t) = w at *
  have hA : a + b * t = w * e := hexp.symm
  rw [hA] at hz ⊢
  have he := right_ne_zero_of_mul hz
  field_simp

theorem rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, Heads.erf, Heads.productLog]

theorem rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, Heads.erf, Heads.productLog]

theorem rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm .real := by
  refine ⟨rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  have h := hE Heads.erf (by simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erf] at h
  exact rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_09.ProductLogarithmDerivativeLaws.real fun g hg => hE g (by simp_all [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
    (SquareRootLaws.real E) (Section08_09.root_pi_mul_real E) (ErfDerivativeLaws.real E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm .complex := by
  refine ⟨rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  have h := hE Heads.erf (by simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erf] at h
  exact rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_09.ProductLogarithmDerivativeLaws.complex fun g hg => hE g (by simp_all [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
    (SquareRootLaws.complex E) (Section08_09.root_pi_mul_complex E) (ErfDerivativeLaws.complex E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

open OSR.Calculus in
/-- `rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.withConstantsOffCut with id := "integration.rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads

theorem rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedFormWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads] <;> decide) rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_off_all_cuts

end

end OSR.Rubi
