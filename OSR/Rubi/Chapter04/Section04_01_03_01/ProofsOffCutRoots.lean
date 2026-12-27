module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedOffCutRoots
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.3.1: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.conditions rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.result
      rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
  casesm* _ ∧ _
  have h1 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := by assumption
  have h2 : I.rootDefined (d * I.sin (e + f * x)) 2 := by assumption
  have w1 : P.powDefined (I.sin (e + f * x)) (2⁻¹) := by assumption
  have z1 : I.rootDefined (I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 w1 (by norm_num)
  have n1 : a + b * I.sin (e + f * x) ≠ 0 := by
    have := L.root_sq _ h1
    first
      | grind
      | exact mul_ne_zero (by assumption) (by rw [L.fn.csc_eq]; exact inv_ne_zero (L.fn.csc_ne _ (by assumption)))
      | exact mul_ne_zero (by assumption) (by rw [L.fn.sec_eq]; exact inv_ne_zero (L.fn.sec_ne _ (by assumption)))
  have n2 : d * I.sin (e + f * x) ≠ 0 := by
    have := L.root_sq _ h2
    first
      | grind
      | exact mul_ne_zero (by assumption) (by rw [L.fn.csc_eq]; exact inv_ne_zero (L.fn.csc_ne _ (by assumption)))
      | exact mul_ne_zero (by assumption) (by rw [L.fn.sec_eq]; exact inv_ne_zero (L.fn.sec_ne _ (by assumption)))
  have n3 : I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ w1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.root_ne_zero h1 n1
  have v1 := L.root_sq _ h1
  have u2 := L.root_ne_zero h2 n2
  have v2 := L.root_sq _ h2
  have u3 := L.root_ne_zero z1 n3
  have v3 := L.root_sq _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize I.root (a + b * I.sin (e + f * x)) 2 = Y0 at *
    generalize I.root (d * I.sin (e + f * x)) 2 = Y1 at *
    generalize I.root (I.sin (e + f * x)) 2 = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.conditions rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.body rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.heads rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.heads]) rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts]))

end OSR.Rubi
