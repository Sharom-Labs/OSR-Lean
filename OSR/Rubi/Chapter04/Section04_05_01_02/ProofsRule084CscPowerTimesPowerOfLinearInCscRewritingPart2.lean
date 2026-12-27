module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.5.1.2 #84 over `ℂ` where the sine is not on the branch cut of the power. -/
def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts : CalculusRule := {rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting with
  id := rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.int (.var "m"), .ne (.var "f") (.int 0)]
  offCutComplex := [.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))]}

def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cuts_of_complexAwayFromLogCut (by decide) (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨.of_forall fun v => by simp [DefinedWithPowers], (hasNonzeroDerivativeNear_sin (env "e")
        (ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts])) t).congr fun v => ?_⟩
      simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex])
    (fun _ _ _ e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [DefinedWithPowers])
    fun E => by
  have L := InterpretationLaws.complex_away_from_log_cut E
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  rw [definedWithPowers_undefinedOnBranchCutsOf_complexAwayFromLogCut] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_singleton.2 rfl)).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hx ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hm hF hx ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
      env "n" = n at *
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨⟨hs, h1⟩, -, h2⟩ := hF
  have hs0 := L.fn.csc_ne _ hs
  have h3 : (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).sin (e + f * x)) n := .inl hx
  have h5 := L.alg.ne_zero _ _ h3
  have h6 := L.pow.ne_zero _ _ h2
  have h7 : a + b * (complexAwayFromLogCut E).fn .csc (e + f * x) =
      (b + a * (complexAwayFromLogCut E).sin (e + f * x)) * ((complexAwayFromLogCut E).sin (e + f * x))⁻¹ := by
    rw [L.fn.csc_eq]; field_simp; ring
  have h8 : b + a * (complexAwayFromLogCut E).sin (e + f * x) ≠ 0 := left_ne_zero_of_mul (h7 ▸ h6)
  have h9 := L.pow.pow_eq_pow_mul_zpow k hs0 (q := k + n) (add_comm _ _)
  have h10 := zpow_ne_zero k hs0
  refine ⟨⟨h3, hs, h1⟩, ⟨L.pow.int_defined _ k h8, L.pow.defined_of_eq_add_int k h3 (add_comm _ _),
    by rw [h9]; exact mul_ne_zero h5 h10⟩, ?_, ?_⟩
  · rw [h7, h9, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
    field_simp
  · simp only [L.fn.csc_eq] at h1 ⊢
    exact hasDerivAt_pow_mul_reciprocal_pow_eq_zero L ((L.fn.sin _).comp x (hasStrictDerivAt_affine e f x).hasDerivAt) h1 h3

end OSR.Rubi
