module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedHalfAnglePowers
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Rubi.Chapter04.Section04_07_07.ProofsHalfAnglePowers

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The half-angle sine is nonzero by the source power. Its integral exponent needs no cut. -/
def rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts with
    id := "integration.rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int (.app2 .mul (.int 2) (.var "n")) :: rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts.conditions }

def rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

theorem rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder.heads .complex :=
  holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <| by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder.heads], fun E _ => ?_⟩
    apply rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts_holds_complex_with_heads_aux E
    · exact fun _ h => h.2
    · intro env hc x hF
      refine ⟨hF, rfl, ?_⟩
      have L := InterpretationLaws.complexWithHeads E
      have ht := hF.self_of_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      simp only [rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAtIntegralDoubleOrder] at hc ht
      slope_values [rubi04_07_07Rule032ExpTimesPowerOfLinearInCosRewritingAwayFromBranchCuts] at hc ht ⊢
      obtain ⟨⟨j, hj⟩, hfg, -⟩ := hc
      obtain ⟨_, hd⟩ := ht
      obtain ⟨_, c2, _⟩ := Section04_07_07.cos_and_sin_eq_half_angle L (env "d") (env "e") x
      have hnz := L.pow.ne_zero _ _ hd
      refine .inr ⟨?_, j, hj⟩
      intro hz
      rw [c2, hz] at hnz
      exact hnz (by linear_combination hfg)

end OSR.Rubi
