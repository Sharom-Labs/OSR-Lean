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
def rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule001PowerOfProductLogOfLinearReduction with
  id := "integration.rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule001PowerOfProductLogOfLinearReduction.heads

theorem rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions.conditions
      rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions.body rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions.result
      rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions, rubi08_09Rule001PowerOfProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp1, hb⟩ := hcs
  obtain ⟨hD, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hP1 := hP.mono fun _ h => K.defined_add_one h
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

theorem rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions.heads rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions.heads rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule001PowerOfProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction with
  id := "integration.rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads

theorem rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.conditions
      rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.body rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.result
      rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions, rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  have hb : b ≠ 0 := hcs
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

theorem rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.heads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.heads rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

/-- The written identity on the domain of its input and denominators. -/
def rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions : CalculusRule := { rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction with
  id := "integration.rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads

theorem rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    ReductionHoldsForAllExponents I P "x" rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.conditions
      rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.body rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.result
      rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions, rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨hp1, hb⟩ := hcs
  obtain ⟨⟨hD, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_zero_of_ne_zero_or_powDefined_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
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

theorem rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.heads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions .real :=
  ⟨Section08_09.allHeadsHaveMeaning_productLog_real, fun E hE => rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.real hE)⟩

theorem rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions.heads rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_09.allHeadsHaveMeaning_productLog_complex, fun E hE => rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReductionWithDenominatorConditions_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Section08_09.ProductLogarithmDerivativeLaws.complex hE)⟩

end OSR.Rubi
