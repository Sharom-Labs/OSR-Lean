module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedOffCutRoots
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.1.1: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.conditions rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.body F'
      [((.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.result
      rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (b * I.fn .csc (c + d * x)) (n) := by assumption
  have z1 : P.powDefined (I.sin (c + d * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (c + d * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (c + d * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (c + d * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (c + d * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (b * I.fn .csc (c + d * x)) (n) = Y0 at *
    generalize P.pow (I.sin (c + d * x)) (n) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.conditions rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.body rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all)).congr fun v => by
      slope_values [rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.heads rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.heads]) rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts]))

end OSR.Rubi
