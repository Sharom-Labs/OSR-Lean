module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 3.1.2 #11 over `ℂ` where `x` and `c x ^ n` are not on the branch cuts. -/
def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts : CalculusRule := {rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting with
  id := rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.var "x", .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts.heads rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cuts_of_complexAwayFromLogCut (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) (fun _ _ hF e he => by
      simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts, rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting, DefinedWithPowers] at hF ⊢
        tauto)
    fun E => by
  have L := InterpretationLaws.complex_away_from_log_cut E
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  rw [definedWithPowers_undefinedOnBranchCutsOf_complexAwayFromLogCut] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_cons_self ..)).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingAwayFromBranchCuts, rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hx ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have h6 : (powerAwayFromLogCut E).powDefined x (m * q) := .inl hx
  have h7 := L.alg.ne_zero _ _ h6
  exact ⟨⟨⟨h1, h2⟩, h6, h7⟩, ⟨h6, ⟨h3, h4⟩, h5⟩, by field_simp, hasDerivAt_zero_nested_pow_ratio L h1 h2 h6⟩

end OSR.Rubi
