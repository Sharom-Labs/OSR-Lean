module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01.StatedRules001To010
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.RewrittenIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: `arctanh` of a monomial and of its inverse, over ℝ and over ℂ -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.conditions rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.body rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.result rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms (v := -1 * env "c" * P.pow t (env "n")) V hT (by ring)
    rw [e]
    exact ⟨by tauto, rfl⟩

theorem rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.conditions rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.result rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hx : P.powDefined t (env "n") := by tauto
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n"))⁻¹ := by tauto
    have w0 : ¬env "c" * P.pow t (env "n") = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul w0
    obtain ⟨d1, e1⟩ := pow_neg_mul_inv_eq_inv_mul_pow (c := env "c") L hx
    have e2 : -1 * P.pow t (-1 * env "n") * (env "c")⁻¹ = -(env "c" * P.pow t (env "n"))⁻¹ := by rw [← e1]; ring
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms V hT rfl
    rw [e2, e1, e]
    exact ⟨by tauto, rfl⟩

theorem rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.conditions rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.body rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.result rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env hc t ht => by
    simp only [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting] at hc ht ⊢
    read_rule at hc ht ⊢
    have hx : P.powDefined t (env "n") := by tauto
    obtain ⟨d1, e1⟩ := pow_neg_mul_inv_eq_inv_mul_pow (c := env "c") L hx
    have w0 := L.alg.ne_zero _ _ hx
    have h0 : ¬(env "c" * P.pow t (env "n"))⁻¹ = 0 := inv_ne_zero (mul_ne_zero hc w0)
    rw [e1, inv_inv]
    exact ⟨by tauto, rfl⟩

theorem rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.conditions rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.result rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hx : P.powDefined t (env "n") := by tauto
    have w0 : ¬env "c" * P.pow t (env "n") = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul w0
    obtain ⟨d1, e1⟩ := pow_neg_mul_inv_eq_inv_mul_pow (c := env "c") L hx
    rw [e1]
    exact ⟨by tauto, rfl⟩

theorem rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

end

end OSR.Rubi
