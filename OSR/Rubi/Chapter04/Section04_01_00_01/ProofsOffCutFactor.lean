module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.0.1: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.cos (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (n + 1) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (n + 1) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.cos (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.cos (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [n] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .csc (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (a * I.sin (e + f * x)) (m + -1 * n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) (-j) (n + -1 * ↑j) h1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (n + -1 * ↑j) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have u3 := L.alg.ne_zero _ _ h2
  have i0 : P.powDefined (a * b) (↑j) := by
    have := L.pow.int_defined (a * b) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (a * b) (↑j) = (a * b) ^ ((j : ℤ)) := by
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
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (a * I.sin (e + f * x)) (m + -1 * n) = Y1 at *
    generalize P.pow (b * I.fn .csc (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.body rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "a")) (by grind)).congr fun v => by
      slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts]))

end OSR.Rubi
