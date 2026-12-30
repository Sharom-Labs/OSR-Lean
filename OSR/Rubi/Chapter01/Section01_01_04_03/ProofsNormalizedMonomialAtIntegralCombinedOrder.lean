module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_04_03.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Removing the cut of `x` does not remove the cut of the normalized sum. -/
def rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder : CalculusRule :=
  { rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder"
    offCutComplex := rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.offCutComplex.drop 1
    conditions := .int (.var "m") :: .int (.app2 .mul (.var "j") (.var "p")) :: rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.conditions }

noncomputable def rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder.heads : List HeadSemantics := rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads

theorem rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder_holds_complex : rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder.heads .complex :=
  .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder.heads, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads])
    (fun E => branchCutsAreThin_of_subset (fun _ h => List.mem_cons_of_mem _ h)
      (fun _ h _ hm => h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
      (rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_branch_cuts_thin_complex E)) (.inl rfl) fun E => by
    have L := InterpretationLaws.complexWithHeads E
    apply rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_of_laws L (cs := rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder.conditions) (fun _ h => h.2.2)
    apply restrictedIntegrandHasValueAndPowers_integral_coordinate
    intro env I P hc x ht z hz

    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAtIntegralCombinedOrder] at hc
    all_goals slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting] at hc ht ⊢

    · exact .inr (.inr ht.1.2.1.1)
    · exact .inr (.inr ht.2.1)
    · obtain ⟨j, hj⟩ := hc.1
      exact .inr (.inr (.inr ⟨L.pow.ne_zero _ _ ht.1.2.1.1, j, hj⟩))
    · obtain ⟨j, hj⟩ := hc.2.1
      exact .inr (.inr (.inr ⟨L.pow.ne_zero _ _ ht.1.2.1.1, j, hj⟩))
    · exact .inl (List.mem_singleton_self _)

end OSR.Rubi
