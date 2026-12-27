module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules035To042OfLinearPowerTimesArctanhOrArccothOfLinearInTanhOrCoth
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhByParts
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 7.3.7: `arctanh (c + d tanh x)`, `arctanh (c + d coth x)`, `arctanh (tan x)`, and `arctanh (cot x)`

The arctanh of a number on its branch cut has no value, so nothing has to be left out.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.x rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.conditions rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.body rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.result rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04 .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_off_all_cuts

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction .real := rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_real

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_off_all_cuts

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.x rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.conditions rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.body rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.result rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04 .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_off_all_cuts

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction .real := rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_real

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_off_all_cuts

theorem rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.x rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.conditions rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.body rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.result rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.heads rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.heads rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.x rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.conditions rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.body rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.result rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.heads rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.heads rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.x rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.conditions rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.body rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.result rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.x rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.conditions rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.body rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.result rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.x rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.conditions rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.body rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.result rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.heads], fun E _ => rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.heads], fun E _ => rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

end OSR.Rubi
