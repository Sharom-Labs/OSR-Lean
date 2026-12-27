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
def rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection : CalculusRule := { rubi08_09Rule004PowerOfProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection"
  conditions := [] }

noncomputable def rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection.heads : List HeadSemantics := rubi08_09Rule004PowerOfProductLogOfXPowerReduction.heads

theorem rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection.conditions
      rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection.body rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection.result
      rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection, rubi08_09Rule004PowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hF ⊢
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

theorem rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection.heads rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection.heads rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule004PowerOfProductLogOfXPowerReductionWithoutSelection_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule005PowerOfProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int 0)] }

noncomputable def rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule005PowerOfProductLogOfXPowerReduction.heads

theorem rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions.conditions
      rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions.body rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions.result
      rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions, rubi08_09Rule005PowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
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
  have hnp : n * p + 1 ≠ 0 := hcs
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

theorem rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule005PowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.heads

theorem rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.conditions
      rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.body rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.result
      rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions, rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hM, ⟨hN, hD⟩, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := hcs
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

theorem rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction with
  id := "integration.rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0)] }

noncomputable def rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.heads

theorem rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.conditions
      rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.body rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.result
      rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions, rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hM, ⟨hN, hD⟩, hP⟩ := hF
  have hm1 : m + n * p + 1 ≠ 0 := hcs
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

theorem rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions.heads rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

end OSR.Rubi
