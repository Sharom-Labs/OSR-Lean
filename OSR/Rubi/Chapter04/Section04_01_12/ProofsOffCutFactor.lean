module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Rubi section 4.1.12: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.body F'
      [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.result
      rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.sin (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.sin (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.body rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((HasNonzeroDerivativeNear.var t)).congr fun v => by
      slope_values [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]))

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.body F'
      [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.result
      rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.cos (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.cos (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.body rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((HasNonzeroDerivativeNear.var t)).congr fun v => by
      slope_values [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]))

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.body F'
      [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.result
      rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.sin (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.sin (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.body rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((HasNonzeroDerivativeNear.var t)).congr fun v => by
      slope_values [rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]))

theorem rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.body F'
      [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.result
      rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.cos (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.cos (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.body rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((HasNonzeroDerivativeNear.var t)).congr fun v => by
      slope_values [rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]))

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.body F'
      [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.result
      rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.sin (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.sin (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.body rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((HasNonzeroDerivativeNear.var t)).congr fun v => by
      slope_values [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]))

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.body F'
      [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.result
      rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.cos (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.cos (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.body rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((HasNonzeroDerivativeNear.var t)).congr fun v => by
      slope_values [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]))

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts

end OSR.Rubi
