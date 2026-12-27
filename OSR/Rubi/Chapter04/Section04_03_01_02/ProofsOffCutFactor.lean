module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.3.1.2: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions F' rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.result
      rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (d * I.cos (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .sec (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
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
  · generalize P.pow (d * I.cos (e + f * x)) (m) = Y0 at *
    generalize P.pow (a + b * I.tan (e + f * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .sec (e + f * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads]) rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]))

end OSR.Rubi
