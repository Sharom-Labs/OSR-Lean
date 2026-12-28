module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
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
# Rubi section 5.3.7: `arctan (c + d tanh x)` and `arctan (c + d coth x)`, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule053ArctanOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule053ArctanOfLinearInTanhReduction.heads rubi05_03_07Rule053ArctanOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule053ArctanOfLinearInTanhReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule053ArctanOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule053ArctanOfLinearInTanhReduction.x rubi05_03_07Rule053ArctanOfLinearInTanhReduction.conditions rubi05_03_07Rule053ArctanOfLinearInTanhReduction.body rubi05_03_07Rule053ArctanOfLinearInTanhReduction.result rubi05_03_07Rule053ArctanOfLinearInTanhReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule053ArctanOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule054ArccotOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule054ArccotOfLinearInTanhReduction.heads rubi05_03_07Rule054ArccotOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule054ArccotOfLinearInTanhReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule054ArccotOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule054ArccotOfLinearInTanhReduction.x rubi05_03_07Rule054ArccotOfLinearInTanhReduction.conditions rubi05_03_07Rule054ArccotOfLinearInTanhReduction.body rubi05_03_07Rule054ArccotOfLinearInTanhReduction.result rubi05_03_07Rule054ArccotOfLinearInTanhReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule054ArccotOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule055ArctanOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule055ArctanOfLinearInCothReduction.heads rubi05_03_07Rule055ArctanOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule055ArctanOfLinearInCothReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule055ArctanOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule055ArctanOfLinearInCothReduction.x rubi05_03_07Rule055ArctanOfLinearInCothReduction.conditions rubi05_03_07Rule055ArctanOfLinearInCothReduction.body rubi05_03_07Rule055ArctanOfLinearInCothReduction.result rubi05_03_07Rule055ArctanOfLinearInCothReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule055ArctanOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule056ArccotOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule056ArccotOfLinearInCothReduction.heads rubi05_03_07Rule056ArccotOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule056ArccotOfLinearInCothReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule056ArccotOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule056ArccotOfLinearInCothReduction.x rubi05_03_07Rule056ArccotOfLinearInCothReduction.conditions rubi05_03_07Rule056ArccotOfLinearInCothReduction.body rubi05_03_07Rule056ArccotOfLinearInCothReduction.result rubi05_03_07Rule056ArccotOfLinearInCothReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule056ArccotOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule057ArctanOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule057ArctanOfLinearInTanhReduction.heads rubi05_03_07Rule057ArctanOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule057ArctanOfLinearInTanhReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule057ArctanOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule057ArctanOfLinearInTanhReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule057ArctanOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule057ArctanOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule057ArctanOfLinearInTanhReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule057ArctanOfLinearInTanhReduction.x rubi05_03_07Rule057ArctanOfLinearInTanhReduction.conditions rubi05_03_07Rule057ArctanOfLinearInTanhReduction.body rubi05_03_07Rule057ArctanOfLinearInTanhReduction.result rubi05_03_07Rule057ArctanOfLinearInTanhReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule057ArctanOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule058ArccotOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule058ArccotOfLinearInTanhReduction.heads rubi05_03_07Rule058ArccotOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule058ArccotOfLinearInTanhReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule058ArccotOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule058ArccotOfLinearInTanhReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule058ArccotOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule058ArccotOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule058ArccotOfLinearInTanhReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule058ArccotOfLinearInTanhReduction.x rubi05_03_07Rule058ArccotOfLinearInTanhReduction.conditions rubi05_03_07Rule058ArccotOfLinearInTanhReduction.body rubi05_03_07Rule058ArccotOfLinearInTanhReduction.result rubi05_03_07Rule058ArccotOfLinearInTanhReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule058ArccotOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule059ArctanOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule059ArctanOfLinearInCothReduction.heads rubi05_03_07Rule059ArctanOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule059ArctanOfLinearInCothReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule059ArctanOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule059ArctanOfLinearInCothReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule059ArctanOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule059ArctanOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule059ArctanOfLinearInCothReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule059ArctanOfLinearInCothReduction.x rubi05_03_07Rule059ArctanOfLinearInCothReduction.conditions rubi05_03_07Rule059ArctanOfLinearInCothReduction.body rubi05_03_07Rule059ArctanOfLinearInCothReduction.result rubi05_03_07Rule059ArctanOfLinearInCothReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule059ArctanOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule060ArccotOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule060ArccotOfLinearInCothReduction.heads rubi05_03_07Rule060ArccotOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule060ArccotOfLinearInCothReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule060ArccotOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule060ArccotOfLinearInCothReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule060ArccotOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule060ArccotOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule060ArccotOfLinearInCothReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule060ArccotOfLinearInCothReduction.x rubi05_03_07Rule060ArccotOfLinearInCothReduction.conditions rubi05_03_07Rule060ArccotOfLinearInCothReduction.body rubi05_03_07Rule060ArccotOfLinearInCothReduction.result rubi05_03_07Rule060ArccotOfLinearInCothReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule060ArccotOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.heads rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.x rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.conditions rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.body rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.result rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.heads rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.x rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.conditions rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.body rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.result rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.heads rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.x rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.conditions rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.body rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.result rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arctan_one_fraction hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.heads rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    have d0 : env "d" ≠ 0 := R.coefficient_ne_zero (one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.x rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.conditions rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.body rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.result rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.integrals
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.hasDerivAt_arccot_one_fraction w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (powerAwayFromLogCut E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.heads rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.x rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.conditions rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.body rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.result rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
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
theorem rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.heads rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.tanh hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.heads) (by simp [rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.x rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.conditions rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.body rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.result rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.tanh hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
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
theorem rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.heads rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.x rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.conditions rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.body rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.result rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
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
theorem rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.heads rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExponentialRatioInArctanByParts.coth hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.heads) (by simp [rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  change ReductionHoldsForAllExponents _ _ rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.x rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.conditions rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.body rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.result rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction.integrals
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExponentialRatioInArctanByParts.coth hT
  have k1 : (complexAwayFromLogCut E).exp = Complex.exp := rfl
  have k2 : (complexAwayFromLogCut E).arctan = ComplexFunctions.arctan := rfl
  have k3 : (complexAwayFromLogCut E).fn .coth = ComplexFunctions.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.hasDerivAt_arccot_two_fractions w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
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
