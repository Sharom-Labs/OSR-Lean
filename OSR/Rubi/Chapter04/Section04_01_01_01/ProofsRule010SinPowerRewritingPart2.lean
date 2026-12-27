module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.1.1.1 #10 over `ℂ` where the sine is not on the branch cut of the power. -/
def rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts : CalculusRule := {rubi04_01_01_01Rule010SinPowerRewriting with
  id := rubi04_01_01_01Rule010SinPowerRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]}

def rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts.heads rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cuts_of_complexAwayFromLogCut (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨.of_forall fun v => by simp [DefinedWithPowers], (hasNonzeroDerivativeNear_sin (env "c")
        (ne_zero_of_conditionHoldsWithPowers hcs "d" (by simp [rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts])) t).congr fun v => ?_⟩
      simp [rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts, rubi04_01_01_01Rule010SinPowerRewriting, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex])
    (fun _ _ _ e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [DefinedWithPowers])
    fun E => by
  have L := InterpretationLaws.complex_away_from_log_cut E
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  rw [definedWithPowers_undefinedOnBranchCutsOf_complexAwayFromLogCut] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_singleton.2 rfl)).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [rubi04_01_01_01Rule010SinPowerRewritingAwayFromBranchCuts, rubi04_01_01_01Rule010SinPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hx ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF hx ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).sin (c + d * x)) n := .inl hx
  have h3 := L.alg.ne_zero _ _ h1
  exact ⟨⟨hF, h1, h3⟩, h1, by field_simp, hasDerivAt_scaled_pow_div_pow_eq_zero L
    ((L.fn.sin _).comp x (hasStrictDerivAt_affine c d x).hasDerivAt) hF h1⟩

end OSR.Rubi
