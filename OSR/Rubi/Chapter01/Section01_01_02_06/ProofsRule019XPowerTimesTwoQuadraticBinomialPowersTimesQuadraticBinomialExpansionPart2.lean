module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 1.1.2.6 #19 over `ℂ` where `x` is not on the branch cut of the power. -/
def rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionAwayFromBranchCuts : CalculusRule := {rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion with
  id := rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.id ++ "AwayFromBranchCuts"
  conditions := []
  offCutComplex := [.var "x"]}

def rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionAwayFromBranchCuts.heads rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cuts_of_complexAwayFromLogCut (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) (fun _ _ _ e he => by
      obtain rfl := List.mem_singleton.1 he
      trivial)
    fun E => by
  have L := InterpretationLaws.complex_away_from_log_cut E
  refine reductionHoldsForAllExponents_of_two_locally_constant_weights (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  rw [definedWithPowers_undefinedOnBranchCutsOf_complexAwayFromLogCut] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_singleton.2 rfl)).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionAwayFromBranchCuts, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hx ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 : (powerAwayFromLogCut E).powDefined x m := .inl hx
  have h6 := L.alg.ne_zero _ _ h4
  have h7 : (powerAwayFromLogCut E).pow x (m + 2) = (powerAwayFromLogCut E).pow x m * x ^ 2 := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := m) (q := m + 2) 2 (L.pow.ne_zero _ _ h4) (by push_cast; rfl)]; norm_cast
  refine ⟨⟨⟨h1, h4, h6⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨.inl hx, h2⟩, h3⟩, ?_, hasDerivAt_const _ _, ?_⟩
  · rw [h7]; field_simp
  · simpa [mul_assoc] using (hasDerivAt_scaled_pow_div_pow_eq_zero L (hasDerivAt_id' x) h1 h4).const_mul f

end OSR.Rubi
