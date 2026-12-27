module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01Version4_16.StatedVersion4_16Rules001To177
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.RewrittenIntegrand
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: integration by parts and rewriting, over ℝ and over ℂ -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.conditions rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.body rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.result rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction] at ht ⊢
  read_rule at ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  have dA := ((ic.hasDerivAt_arctanh _ hT).comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b") |>.const_add (env "a")
  have hB := (hasDerivAt_id' t).fun_mul ((L.pow.deriv _ _ hw).comp t dA)
  have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
  refine ⟨fun v => v * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * v)) (env "p"), fun _ => -1 * env "b" * env "c" * env "p", _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · simp only [Function.comp_apply, e1, e2]
    ring_nf
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.heads rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.heads], fun E _ => rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.heads rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction.heads], fun E _ => rubi07_03_01Version4_16Rule001PowerOfLinearInArctanhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.conditions rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.body rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.result rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms (v := -1 * env "c" * P.pow t (env "n")) V hT (by ring)
    rw [e]
    exact ⟨by tauto, rfl⟩

theorem rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule170PowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.conditions rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.body rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.result rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms (v := -1 * env "c" * P.pow t (env "n")) V hT (by ring)
    rw [e]
    exact ⟨by tauto, rfl⟩

theorem rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule176XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.conditions rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.result rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting] at ht ⊢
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

theorem rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule171PowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.conditions rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.result rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting] at ht ⊢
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

theorem rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => rubi07_03_01Version4_16Rule177XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

end

end OSR.Rubi
