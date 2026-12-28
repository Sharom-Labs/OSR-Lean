module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 5.3.7: `arctan (c + d tan x)` and `arctan (c + d cot x)`, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule029ArctanOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule029ArctanOfLinearInTanReduction.heads rubi05_03_07Rule029ArctanOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule029ArctanOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule029ArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule029ArctanOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule029ArctanOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule029ArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule029ArctanOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule029ArctanOfLinearInTanReduction.x rubi05_03_07Rule029ArctanOfLinearInTanReduction.conditions rubi05_03_07Rule029ArctanOfLinearInTanReduction.body rubi05_03_07Rule029ArctanOfLinearInTanReduction.result rubi05_03_07Rule029ArctanOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule029ArctanOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule030ArccotOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule030ArccotOfLinearInTanReduction.heads rubi05_03_07Rule030ArccotOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule030ArccotOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule030ArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule030ArccotOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule030ArccotOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule030ArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule030ArccotOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule030ArccotOfLinearInTanReduction.x rubi05_03_07Rule030ArccotOfLinearInTanReduction.conditions rubi05_03_07Rule030ArccotOfLinearInTanReduction.body rubi05_03_07Rule030ArccotOfLinearInTanReduction.result rubi05_03_07Rule030ArccotOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule030ArccotOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule031ArctanOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule031ArctanOfLinearInCotReduction.heads rubi05_03_07Rule031ArctanOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule031ArctanOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule031ArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule031ArctanOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule031ArctanOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule031ArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule031ArctanOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule031ArctanOfLinearInCotReduction.x rubi05_03_07Rule031ArctanOfLinearInCotReduction.conditions rubi05_03_07Rule031ArctanOfLinearInCotReduction.body rubi05_03_07Rule031ArctanOfLinearInCotReduction.result rubi05_03_07Rule031ArctanOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule031ArctanOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule032ArccotOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule032ArccotOfLinearInCotReduction.heads rubi05_03_07Rule032ArccotOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule032ArccotOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule032ArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule032ArccotOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule032ArccotOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule032ArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule032ArccotOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule032ArccotOfLinearInCotReduction.x rubi05_03_07Rule032ArccotOfLinearInCotReduction.conditions rubi05_03_07Rule032ArccotOfLinearInCotReduction.body rubi05_03_07Rule032ArccotOfLinearInCotReduction.result rubi05_03_07Rule032ArccotOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule032ArccotOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule033ArctanOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule033ArctanOfLinearInTanReduction.heads rubi05_03_07Rule033ArctanOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule033ArctanOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule033ArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule033ArctanOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule033ArctanOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule033ArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule033ArctanOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule033ArctanOfLinearInTanReduction.x rubi05_03_07Rule033ArctanOfLinearInTanReduction.conditions rubi05_03_07Rule033ArctanOfLinearInTanReduction.body rubi05_03_07Rule033ArctanOfLinearInTanReduction.result rubi05_03_07Rule033ArctanOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule033ArctanOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule034ArccotOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule034ArccotOfLinearInTanReduction.heads rubi05_03_07Rule034ArccotOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule034ArccotOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule034ArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule034ArccotOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule034ArccotOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule034ArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule034ArccotOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule034ArccotOfLinearInTanReduction.x rubi05_03_07Rule034ArccotOfLinearInTanReduction.conditions rubi05_03_07Rule034ArccotOfLinearInTanReduction.body rubi05_03_07Rule034ArccotOfLinearInTanReduction.result rubi05_03_07Rule034ArccotOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule034ArccotOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule035ArctanOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule035ArctanOfLinearInCotReduction.heads rubi05_03_07Rule035ArctanOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule035ArctanOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule035ArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule035ArctanOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule035ArctanOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule035ArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule035ArctanOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule035ArctanOfLinearInCotReduction.x rubi05_03_07Rule035ArctanOfLinearInCotReduction.conditions rubi05_03_07Rule035ArctanOfLinearInCotReduction.body rubi05_03_07Rule035ArctanOfLinearInCotReduction.result rubi05_03_07Rule035ArctanOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule035ArctanOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule036ArccotOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule036ArccotOfLinearInCotReduction.heads rubi05_03_07Rule036ArccotOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule036ArccotOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule036ArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule036ArccotOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule036ArccotOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule036ArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule036ArccotOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule036ArccotOfLinearInCotReduction.x rubi05_03_07Rule036ArccotOfLinearInCotReduction.conditions rubi05_03_07Rule036ArccotOfLinearInCotReduction.body rubi05_03_07Rule036ArccotOfLinearInCotReduction.result rubi05_03_07Rule036ArccotOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule036ArccotOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.heads rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.x rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.conditions rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.body rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.result rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.heads rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.x rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.conditions rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.body rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.result rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.heads rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.x rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.conditions rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.body rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.result rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.heads rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.x rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.conditions rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.body rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.result rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.heads rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.x rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.conditions rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.body rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.result rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.heads rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tan hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.heads) (by simp [rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.x rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.conditions rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.body rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.result rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tan hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.heads rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.x rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.conditions rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.body rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.result rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.heads rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.cot hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.heads) (by simp [rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.x rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.conditions rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.body rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.result rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.cot hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

end OSR.Rubi
