module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules043To050OfArctanhOrArccothOfTanOrCot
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

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04 .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.heads rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.heads rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.heads rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.heads rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.heads], fun E _ => rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
