module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Product-logarithm reductions without rule-selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection : CalculusRule := { rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection"
  conditions := [] }

noncomputable def rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection.heads : List HeadSemantics := rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads

theorem rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection.conditions
      rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection.body rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection.result
      rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection, rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hF ⊢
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

theorem rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection.heads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection.heads rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithoutSelection_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int 0)] }

noncomputable def rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads

theorem rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.conditions
      rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.body rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.result
      rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions, rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  have hnp : n * p + 1 ≠ 0 := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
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

theorem rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule029XPowerOverLinearInProductLogReduction with
  id := "integration.rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.var "a") (.int 0)] }

noncomputable def rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule029XPowerOverLinearInProductLogReduction.heads

theorem rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions.conditions
      rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions.body rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions.result
      rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions, rubi08_09Rule029XPowerOverLinearInProductLogReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  obtain ⟨hm1, ha⟩ := hcs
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

theorem rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions.heads rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions.heads rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule029XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule031XPowerOverLinearInProductLogReduction with
  id := "integration.rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule031XPowerOverLinearInProductLogReduction.heads

theorem rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions.conditions
      rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions.body rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions.result
      rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions, rubi08_09Rule031XPowerOverLinearInProductLogReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  obtain ⟨hM, hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := hcs
  have ht := K.ne_zero _ _ hM.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((K.hasDerivAt_pow_div hM1.self_of_nhds).mul_const (d * (m + 1))⁻¹).fun_add hΦ.fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one m ht]
  generalize W (a * t) = w at *
  field_simp
  ring

theorem rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions.heads rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions.heads rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule031XPowerOverLinearInProductLogReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads

theorem rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.conditions
      rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.body rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.result
      rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions, rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := hcs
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

theorem rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0)] }

noncomputable def rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads

theorem rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.conditions
      rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.body rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.result
      rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions, rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + n * p + 1 ≠ 0 := hcs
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

theorem rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

end OSR.Rubi
