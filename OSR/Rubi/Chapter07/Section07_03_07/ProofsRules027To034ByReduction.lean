module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules027To034OfArctanhOrArccothOfLinearInTanhOrCoth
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

theorem rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule027ArctanhOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule028ArccothOfLinearInTanhReduction.heads rubi07_03_07Rule028ArccothOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule029ArctanhOfLinearInCothReduction.heads rubi07_03_07Rule029ArctanhOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule030ArccothOfLinearInCothReduction.heads rubi07_03_07Rule030ArccothOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.heads rubi07_03_07Rule031ArctanhOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule032ArccothOfLinearInTanhReduction.heads rubi07_03_07Rule032ArccothOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule033ArctanhOfLinearInCothReduction.heads rubi07_03_07Rule033ArctanhOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule034ArccothOfLinearInCothReduction.heads rubi07_03_07Rule034ArccothOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule034ArccothOfLinearInCothReduction.heads], fun E _ => rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

end OSR.Rubi
