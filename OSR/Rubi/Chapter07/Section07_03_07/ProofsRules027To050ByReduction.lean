module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To050
public import OSR.Toolkit.LinearCombination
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

theorem rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.x rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.conditions rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.body rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.result rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule027ArctanhOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule027ArctanhOfLinearInTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule027ArctanhOfLinearInTanhReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule028ArccothOfLinearInTanhReduction.x rubi07_03_07Rule028ArccothOfLinearInTanhReduction.conditions rubi07_03_07Rule028ArccothOfLinearInTanhReduction.body rubi07_03_07Rule028ArccothOfLinearInTanhReduction.result rubi07_03_07Rule028ArccothOfLinearInTanhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule028ArccothOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule028ArccothOfLinearInTanhReduction.heads rubi07_03_07Rule028ArccothOfLinearInTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule028ArccothOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule028ArccothOfLinearInTanhReduction.heads rubi07_03_07Rule028ArccothOfLinearInTanhReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule028ArccothOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule029ArctanhOfLinearInCothReduction.x rubi07_03_07Rule029ArctanhOfLinearInCothReduction.conditions rubi07_03_07Rule029ArctanhOfLinearInCothReduction.body rubi07_03_07Rule029ArctanhOfLinearInCothReduction.result rubi07_03_07Rule029ArctanhOfLinearInCothReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule029ArctanhOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule029ArctanhOfLinearInCothReduction.heads rubi07_03_07Rule029ArctanhOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule029ArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule029ArctanhOfLinearInCothReduction.heads rubi07_03_07Rule029ArctanhOfLinearInCothReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule029ArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule030ArccothOfLinearInCothReduction.x rubi07_03_07Rule030ArccothOfLinearInCothReduction.conditions rubi07_03_07Rule030ArccothOfLinearInCothReduction.body rubi07_03_07Rule030ArccothOfLinearInCothReduction.result rubi07_03_07Rule030ArccothOfLinearInCothReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule030ArccothOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule030ArccothOfLinearInCothReduction.heads rubi07_03_07Rule030ArccothOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule030ArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule030ArccothOfLinearInCothReduction.heads rubi07_03_07Rule030ArccothOfLinearInCothReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule030ArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.x rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.conditions rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.body rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.result rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule031ArctanhOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d"),
    fun _ => -(env "b" * (1 + env "c" + env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule031ArctanhOfLinearInTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule031ArctanhOfLinearInTanhReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule032ArccothOfLinearInTanhReduction.x rubi07_03_07Rule032ArccothOfLinearInTanhReduction.conditions rubi07_03_07Rule032ArccothOfLinearInTanhReduction.body rubi07_03_07Rule032ArccothOfLinearInTanhReduction.result rubi07_03_07Rule032ArccothOfLinearInTanhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule032ArccothOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d"),
    fun _ => -(env "b" * (1 + env "c" + env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule032ArccothOfLinearInTanhReduction.heads rubi07_03_07Rule032ArccothOfLinearInTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule032ArccothOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule032ArccothOfLinearInTanhReduction.heads rubi07_03_07Rule032ArccothOfLinearInTanhReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule032ArccothOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule033ArctanhOfLinearInCothReduction.x rubi07_03_07Rule033ArctanhOfLinearInCothReduction.conditions rubi07_03_07Rule033ArctanhOfLinearInCothReduction.body rubi07_03_07Rule033ArctanhOfLinearInCothReduction.result rubi07_03_07Rule033ArctanhOfLinearInCothReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule033ArctanhOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d"),
    fun _ => -(env "b" * (1 - env "c" - env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule033ArctanhOfLinearInCothReduction.heads rubi07_03_07Rule033ArctanhOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule033ArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule033ArctanhOfLinearInCothReduction.heads rubi07_03_07Rule033ArctanhOfLinearInCothReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule033ArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule034ArccothOfLinearInCothReduction.x rubi07_03_07Rule034ArccothOfLinearInCothReduction.conditions rubi07_03_07Rule034ArccothOfLinearInCothReduction.body rubi07_03_07Rule034ArccothOfLinearInCothReduction.result rubi07_03_07Rule034ArccothOfLinearInCothReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule034ArccothOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d"),
    fun _ => -(env "b" * (1 - env "c" - env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule034ArccothOfLinearInCothReduction.heads rubi07_03_07Rule034ArccothOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule034ArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule034ArccothOfLinearInCothReduction.heads rubi07_03_07Rule034ArccothOfLinearInCothReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule034ArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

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

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction .real := rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_real

theorem rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction .complex := rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_complex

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

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction .real := rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_real

theorem rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction.heads rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction .complex := rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_complex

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

theorem rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction.heads rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction .complex :=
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

theorem rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction.heads rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction .complex :=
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

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction .complex :=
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

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionCopyFrom07_03_04 .complex :=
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

theorem rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.heads rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy.heads], fun E _ => rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.x rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.conditions rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.body rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.result rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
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
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.heads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.heads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction.heads], fun E _ => rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.x rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.conditions rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.body rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.result rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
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
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.x rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.conditions rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.body rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.result rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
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
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.heads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.heads], fun E _ => rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.heads rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy.heads], fun E _ => rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.x rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.conditions rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.body rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.result rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.heads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.heads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.x rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.conditions rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.body rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.result rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.heads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.heads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.x rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.conditions rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.body rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.result rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.heads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.heads], fun E _ => rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.heads rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy.heads], fun E _ => rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.x rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.conditions rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.body rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.result rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.heads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.heads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.x rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.conditions rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.body rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.result rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.heads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.heads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.x rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.conditions rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.body rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.result rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.heads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.heads], fun E _ => rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.heads rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy.heads], fun E _ => rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.x rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.conditions rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.body rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.result rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hd, hr⟩ := hasDerivAt_tan_linear_and_sec_two_mul F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.heads rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.heads rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule043ArctanhOfTanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule043ArctanhOfTanReduction.heads rubi07_03_07Rule043ArctanhOfTanReduction .real := rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04_holds_real

theorem rubi07_03_07Rule043ArctanhOfTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule043ArctanhOfTanReduction.heads rubi07_03_07Rule043ArctanhOfTanReduction .complex := rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04_holds_complex

theorem rubi07_03_07Rule044ArccothOfTanReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule044ArccothOfTanReduction.x rubi07_03_07Rule044ArccothOfTanReduction.conditions rubi07_03_07Rule044ArccothOfTanReduction.body rubi07_03_07Rule044ArccothOfTanReduction.result rubi07_03_07Rule044ArccothOfTanReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule044ArccothOfTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hd, hr⟩ := hasDerivAt_tan_linear_and_sec_two_mul F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule044ArccothOfTanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule044ArccothOfTanReduction.heads rubi07_03_07Rule044ArccothOfTanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule044ArccothOfTanReduction.heads], fun E _ => rubi07_03_07Rule044ArccothOfTanReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule044ArccothOfTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule044ArccothOfTanReduction.heads rubi07_03_07Rule044ArccothOfTanReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule044ArccothOfTanReduction.heads], fun E _ => rubi07_03_07Rule044ArccothOfTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule045ArctanhOfCotReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule045ArctanhOfCotReduction.x rubi07_03_07Rule045ArctanhOfCotReduction.conditions rubi07_03_07Rule045ArctanhOfCotReduction.body rubi07_03_07Rule045ArctanhOfCotReduction.result rubi07_03_07Rule045ArctanhOfCotReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule045ArctanhOfCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hd, hr⟩ := hasDerivAt_cot_linear_and_sec_two_mul F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule045ArctanhOfCotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule045ArctanhOfCotReduction.heads rubi07_03_07Rule045ArctanhOfCotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule045ArctanhOfCotReduction.heads], fun E _ => rubi07_03_07Rule045ArctanhOfCotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule045ArctanhOfCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule045ArctanhOfCotReduction.heads rubi07_03_07Rule045ArctanhOfCotReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule045ArctanhOfCotReduction.heads], fun E _ => rubi07_03_07Rule045ArctanhOfCotReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule046ArccothOfCotReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule046ArccothOfCotReduction.x rubi07_03_07Rule046ArccothOfCotReduction.conditions rubi07_03_07Rule046ArccothOfCotReduction.body rubi07_03_07Rule046ArccothOfCotReduction.result rubi07_03_07Rule046ArccothOfCotReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule046ArccothOfCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hd, hr⟩ := hasDerivAt_cot_linear_and_sec_two_mul F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule046ArccothOfCotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule046ArccothOfCotReduction.heads rubi07_03_07Rule046ArccothOfCotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule046ArccothOfCotReduction.heads], fun E _ => rubi07_03_07Rule046ArccothOfCotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule046ArccothOfCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule046ArccothOfCotReduction.heads rubi07_03_07Rule046ArccothOfCotReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule046ArccothOfCotReduction.heads], fun E _ => rubi07_03_07Rule046ArccothOfCotReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.x rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.conditions rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.body rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.result rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := hasDerivAt_tan_linear_and_sec_two_mul F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.heads], fun E _ => rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.heads], fun E _ => rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.x rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.conditions rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.body rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.result rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := hasDerivAt_tan_linear_and_sec_two_mul F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04 .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.heads], fun E _ => rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.x rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.conditions rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.body rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.result rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := hasDerivAt_tan_linear_and_sec_two_mul F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.heads], fun E _ => rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.heads], fun E _ => rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.x rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.conditions rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.body rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.result rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := hasDerivAt_tan_linear_and_sec_two_mul F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.heads rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.heads], fun E _ => rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.heads rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.heads], fun E _ => rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.x rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.conditions rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.body rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.result rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := hasDerivAt_cot_linear_and_sec_two_mul F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.heads rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.heads], fun E _ => rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.heads rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.heads], fun E _ => rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.x rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.conditions rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.body rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.result rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := hasDerivAt_cot_linear_and_sec_two_mul F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.heads rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.heads], fun E _ => rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.heads rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.heads], fun E _ => rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
