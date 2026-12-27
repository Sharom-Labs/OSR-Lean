module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.4.2: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "m") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.result
      rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "I1" = I1, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (b * P.pow (I.sin (e + f * x)) p) (m) := by assumption
  have h2 : P.powDefined (I.sin (e + f * x)) (p) := by assumption
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.sin (e + f * x)) (m * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (b * P.pow (I.sin (e + f * x)) p) (m) = Y0 at *
    generalize P.pow (I.sin (e + f * x)) (p) = Y1 at *
    generalize P.pow (c + d * I.sin (e + f * x)) (n) = Y2 at *
    generalize P.pow (b * I.sin (e + f * x)) (m * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.body rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.heads rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts.heads]) rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAwayFromBranchCuts]))

theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "m") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.conditions F' rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.result
      rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "I1" = I1, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (b * P.pow (I.cos (e + f * x)) p) (m) := by assumption
  have h2 : P.powDefined (I.cos (e + f * x)) (p) := by assumption
  have h3 : P.powDefined (c + d * I.cos (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (m * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (b * P.pow (I.cos (e + f * x)) p) (m) = Y0 at *
    generalize P.pow (I.cos (e + f * x)) (p) = Y1 at *
    generalize P.pow (c + d * I.cos (e + f * x)) (n) = Y2 at *
    generalize P.pow (b * I.cos (e + f * x)) (m * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.body rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.heads rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts.heads]) rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAwayFromBranchCuts]))

theorem rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "m") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.result
      rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "I1" = I1, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (b * P.pow (I.sin (e + f * x)) p) (m) := by assumption
  have h2 : P.powDefined (I.sin (e + f * x)) (p) := by assumption
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.sin (e + f * x)) (m * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (b * P.pow (I.sin (e + f * x)) p) (m) = Y0 at *
    generalize P.pow (I.sin (e + f * x)) (p) = Y1 at *
    generalize P.pow (c + d * I.sin (e + f * x)) (n) = Y2 at *
    generalize P.pow (b * I.sin (e + f * x)) (m * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.body rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.heads rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts.heads]) rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAwayFromBranchCuts]))

theorem rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "m") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.conditions F' rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.result
      rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "I1" = I1, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (b * P.pow (I.cos (e + f * x)) p) (m) := by assumption
  have h2 : P.powDefined (I.cos (e + f * x)) (p) := by assumption
  have h3 : P.powDefined (c + d * I.cos (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (m * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (b * P.pow (I.cos (e + f * x)) p) (m) = Y0 at *
    generalize P.pow (I.cos (e + f * x)) (p) = Y1 at *
    generalize P.pow (c + d * I.cos (e + f * x)) (n) = Y2 at *
    generalize P.pow (b * I.cos (e + f * x)) (m * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.conditions rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.body rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.heads rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts.heads]) rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAwayFromBranchCuts]))

end OSR.Rubi
