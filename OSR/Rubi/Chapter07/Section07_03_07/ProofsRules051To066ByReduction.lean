module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules051To072AndUnreleasedRules071To072
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhByParts
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 7.3.7: `arctanh (c + d tan x)` and `arctanh (c + d cot x)`, over ℂ

The arctanh of a number on its branch cut has no value, so nothing has to be left out.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi07_03_07Rule051ArctanhOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule051ArctanhOfLinearInTanReduction.heads rubi07_03_07Rule051ArctanhOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule051ArctanhOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule051ArctanhOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule051ArctanhOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule051ArctanhOfLinearInTanReduction.x rubi07_03_07Rule051ArctanhOfLinearInTanReduction.conditions rubi07_03_07Rule051ArctanhOfLinearInTanReduction.body rubi07_03_07Rule051ArctanhOfLinearInTanReduction.result rubi07_03_07Rule051ArctanhOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule051ArctanhOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule052ArccothOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule052ArccothOfLinearInTanReduction.heads rubi07_03_07Rule052ArccothOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule052ArccothOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule052ArccothOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule052ArccothOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule052ArccothOfLinearInTanReduction.x rubi07_03_07Rule052ArccothOfLinearInTanReduction.conditions rubi07_03_07Rule052ArccothOfLinearInTanReduction.body rubi07_03_07Rule052ArccothOfLinearInTanReduction.result rubi07_03_07Rule052ArccothOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule052ArccothOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule053ArctanhOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule053ArctanhOfLinearInCotReduction.heads rubi07_03_07Rule053ArctanhOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule053ArctanhOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule053ArctanhOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule053ArctanhOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule053ArctanhOfLinearInCotReduction.x rubi07_03_07Rule053ArctanhOfLinearInCotReduction.conditions rubi07_03_07Rule053ArctanhOfLinearInCotReduction.body rubi07_03_07Rule053ArctanhOfLinearInCotReduction.result rubi07_03_07Rule053ArctanhOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule053ArctanhOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule054ArccothOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule054ArccothOfLinearInCotReduction.heads rubi07_03_07Rule054ArccothOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule054ArccothOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule054ArccothOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule054ArccothOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule054ArccothOfLinearInCotReduction.x rubi07_03_07Rule054ArccothOfLinearInCotReduction.conditions rubi07_03_07Rule054ArccothOfLinearInCotReduction.body rubi07_03_07Rule054ArccothOfLinearInCotReduction.result rubi07_03_07Rule054ArccothOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule054ArccothOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule055ArctanhOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule055ArctanhOfLinearInTanReduction.heads rubi07_03_07Rule055ArctanhOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule055ArctanhOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule055ArctanhOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule055ArctanhOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule055ArctanhOfLinearInTanReduction.x rubi07_03_07Rule055ArctanhOfLinearInTanReduction.conditions rubi07_03_07Rule055ArctanhOfLinearInTanReduction.body rubi07_03_07Rule055ArctanhOfLinearInTanReduction.result rubi07_03_07Rule055ArctanhOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule055ArctanhOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d"),
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule056ArccothOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule056ArccothOfLinearInTanReduction.heads rubi07_03_07Rule056ArccothOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule056ArccothOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule056ArccothOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule056ArccothOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule056ArccothOfLinearInTanReduction.x rubi07_03_07Rule056ArccothOfLinearInTanReduction.conditions rubi07_03_07Rule056ArccothOfLinearInTanReduction.body rubi07_03_07Rule056ArccothOfLinearInTanReduction.result rubi07_03_07Rule056ArccothOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule056ArccothOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d"),
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule057ArctanhOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule057ArctanhOfLinearInCotReduction.heads rubi07_03_07Rule057ArctanhOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule057ArctanhOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule057ArctanhOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule057ArctanhOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule057ArctanhOfLinearInCotReduction.x rubi07_03_07Rule057ArctanhOfLinearInCotReduction.conditions rubi07_03_07Rule057ArctanhOfLinearInCotReduction.body rubi07_03_07Rule057ArctanhOfLinearInCotReduction.result rubi07_03_07Rule057ArctanhOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule057ArctanhOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d")),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d"), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule058ArccothOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule058ArccothOfLinearInCotReduction.heads rubi07_03_07Rule058ArccothOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule058ArccothOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule058ArccothOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule058ArccothOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule058ArccothOfLinearInCotReduction.x rubi07_03_07Rule058ArccothOfLinearInCotReduction.conditions rubi07_03_07Rule058ArccothOfLinearInCotReduction.body rubi07_03_07Rule058ArccothOfLinearInCotReduction.result rubi07_03_07Rule058ArccothOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule058ArccothOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d")),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d"), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.heads rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.x rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.conditions rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.body rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.result rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.heads rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.x rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.conditions rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.body rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.result rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.heads rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.x rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.conditions rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.body rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.result rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.heads rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.x rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.conditions rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.body rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.result rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.derivative_div_one_sub_sq_eq_one_fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.heads rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.x rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.conditions rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.body rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.result rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.heads rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.heads) (by simp [rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.x rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.conditions rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.body rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.result rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExponentialRatioInArctanByParts.tan hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.heads rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.x rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.conditions rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.body rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.result rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹, _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.heads rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.heads) (by simp [rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  have A := InverseFunctionDerivativeLaws.complex_with_heads E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change ReductionHoldsForAllExponents _ _ rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.x rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.conditions rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.body rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.result rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExponentialRatioInArctanByParts.cot hT).to_exponential_ratio
  have k1 : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have k2 : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.derivative_div_one_sub_sq_eq_two_fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExtension.complexWithHeads E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹, _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

end OSR.Rubi
