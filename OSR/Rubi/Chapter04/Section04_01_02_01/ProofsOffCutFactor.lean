module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.2.1: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.result
      rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (c * P.pow (d * I.sin (e + f * x)) p) (n) := by assumption
  have h3 : P.powDefined (d * I.sin (e + f * x)) (p) := by assumption
  have z1 : P.powDefined (d * I.sin (e + f * x)) (n * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n3 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-j) 1 0 (p * (n + -1 * ↑j)) h3 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (n + -1 * ↑j) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (c) (↑j) := by
    have := L.pow.int_defined (c) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (c) (↑j) = (c) ^ ((j : ℤ)) := by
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
    generalize P.pow (a + b * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (c * P.pow (d * I.sin (e + f * x)) p) (n) = Y1 at *
    generalize P.pow (d * I.sin (e + f * x)) (p) = Y2 at *
    generalize P.pow (d * I.sin (e + f * x)) (n * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.result
      rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a + b * I.cos (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (c * P.pow (d * I.cos (e + f * x)) p) (n) := by assumption
  have h3 : P.powDefined (d * I.cos (e + f * x)) (p) := by assumption
  have z1 : P.powDefined (d * I.cos (e + f * x)) (n * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have c0 : I.cos (e + f * x) ≠ 0 := fun h => n3 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-j) 1 0 (p * (n + -1 * ↑j)) h3 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (n + -1 * ↑j) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (c) (↑j) := by
    have := L.pow.int_defined (c) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (c) (↑j) = (c) ^ ((j : ℤ)) := by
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
    generalize P.pow (a + b * I.cos (e + f * x)) (m) = Y0 at *
    generalize P.pow (c * P.pow (d * I.cos (e + f * x)) p) (n) = Y1 at *
    generalize P.pow (d * I.cos (e + f * x)) (p) = Y2 at *
    generalize P.pow (d * I.cos (e + f * x)) (n * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.heads rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAwayFromBranchCuts]))

end OSR.Rubi
