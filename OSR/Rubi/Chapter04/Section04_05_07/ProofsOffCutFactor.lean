module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.7: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.result
      rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (b * P.pow (c * I.fn .sec (e + f * x)) n) (p) := by assumption
  have h2 : P.powDefined (c * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (c * I.fn .sec (e + f * x)) (n * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-j) 1 0 (n * (p + -1 * ↑j)) h2 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (b) (↑j) := by
    have := L.pow.int_defined (b) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (b) (↑j) = (b) ^ ((j : ℤ)) := by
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
    generalize P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) (p) = Y0 at *
    generalize P.pow (c * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (c * I.fn .sec (e + f * x)) (n * p) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.body rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.heads rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts.heads]) rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_07Rule004SecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (b * P.pow (c * I.fn .sec (e + f * x)) n) (p) := by assumption
  have h2 : P.powDefined (c * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (c * I.fn .sec (e + f * x)) (n * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-j) 1 0 (n * (p + -1 * ↑j)) h2 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (b) (↑j) := by
    have := L.pow.int_defined (b) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (b) (↑j) = (b) ^ ((j : ℤ)) := by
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
    generalize P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) (p) = Y0 at *
    generalize P.pow (c * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (c * I.fn .sec (e + f * x)) (n * p) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_07Rule007FunctionTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "m")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions F' rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.result
      rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (d * I.cos (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * P.pow (c * I.fn .sec (e + f * x)) n) (p) := by assumption
  have h3 : P.powDefined (c * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (I.fn .sec (e + f * x) * d⁻¹) (-1 * m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [L.pow.pow_int]
    generalize P.pow (d * I.cos (e + f * x)) (m) = Y0 at *
    generalize P.pow (a + b * P.pow (c * I.fn .sec (e + f * x)) n) (p) = Y1 at *
    generalize P.pow (c * I.fn .sec (e + f * x)) (n) = Y2 at *
    generalize P.pow (I.fn .sec (e + f * x) * d⁻¹) (-1 * m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.body rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads]) rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]))

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "m")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions F' rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.result
      rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (d * I.fn .cot (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * P.pow (c * I.fn .sec (e + f * x)) n) (p) := by assumption
  have h3 : P.powDefined (c * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (I.tan (e + f * x) * d⁻¹) (-1 * m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (e + f * x))
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (e + f * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have tc0 : I.fn .cot (e + f * x) = (I.tan (e + f * x))⁻¹ := by rw [L.fn.tan_eq, L.fn.cot_eq]; field_simp
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [L.pow.pow_int]
    generalize P.pow (d * I.fn .cot (e + f * x)) (m) = Y0 at *
    generalize P.pow (a + b * P.pow (c * I.fn .sec (e + f * x)) n) (p) = Y1 at *
    generalize P.pow (c * I.fn .sec (e + f * x)) (n) = Y2 at *
    generalize P.pow (I.tan (e + f * x) * d⁻¹) (-1 * m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    try simp only [tc0, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.body rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads]) rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]))

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "m")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions F' rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.result
      rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (d * I.fn .csc (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * P.pow (c * I.fn .sec (e + f * x)) n) (p) := by assumption
  have h3 : P.powDefined (c * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (I.sin (e + f * x) * d⁻¹) (-1 * m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [L.pow.pow_int]
    generalize P.pow (d * I.fn .csc (e + f * x)) (m) = Y0 at *
    generalize P.pow (a + b * P.pow (c * I.fn .sec (e + f * x)) n) (p) = Y1 at *
    generalize P.pow (c * I.fn .sec (e + f * x)) (n) = Y2 at *
    generalize P.pow (I.sin (e + f * x) * d⁻¹) (-1 * m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.conditions rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.body rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts.heads]) rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]))

end OSR.Rubi
