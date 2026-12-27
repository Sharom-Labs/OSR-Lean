module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules001To020
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhOfFunction
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: integration by parts, and `arctanh` as two logarithms, over ℝ and over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.conditions rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.body rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.result rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arctanh_comp ic (dl (env "c") (env "d")) hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t) = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.heads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.heads], fun E _ => rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.heads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction.heads], fun E _ => rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.conditions rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.body rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.result rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arctanh_comp ic (dl (env "c") (env "d")) hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t) = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.heads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.heads], fun E _ => rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.heads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy.heads], fun E _ => rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.conditions rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.body rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.result rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arctanh_comp ic (dl (env "c") (env "d")) hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t) = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.heads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.heads rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.conditions rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.body rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.result rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arccoth_comp ic (dl (env "c") (env "d")) u0 hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT u0
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)⁻¹) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹ = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.heads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.heads], fun E _ => rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.heads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction.heads], fun E _ => rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.conditions rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.body rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.result rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arccoth_comp ic (dl (env "c") (env "d")) u0 hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT u0
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)⁻¹) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹ = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.heads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.heads], fun E _ => rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.heads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy.heads], fun E _ => rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.conditions rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.body rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.result rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arccoth_comp ic (dl (env "c") (env "d")) u0 hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT u0
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)⁻¹) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹ = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.heads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.heads rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.conditions rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.body rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.result rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion] at ht ⊢
  read_rule at ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + env "c" + env "d" * t = 1 + (env "c" + env "d" * t) := by ring
  have s2 : 1 + -1 * env "c" + -1 * env "d" * t = 1 + -(env "c" + env "d" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · rw [s1, s2, e]
    ring
  all_goals
    try rw [s1]
    try rw [s2]
    tauto

theorem rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.heads rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.heads], fun E _ => rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.heads rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion.heads], fun E _ => rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.conditions rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.body rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.result rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion] at ht ⊢
  read_rule at ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : (1 + env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 + (env "c" + env "d" * t)⁻¹ := by field_simp; ring
  have s2 : (-1 + env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 + -(env "c" + env "d" * t)⁻¹ := by field_simp; ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · rw [s1, s2, e]
    ring
  all_goals
    try rw [s1]
    try rw [s2]
    tauto

theorem rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.heads rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.heads], fun E _ => rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion_holds_of_laws (.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.heads rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion.heads], fun E _ => rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

end OSR.Rubi
