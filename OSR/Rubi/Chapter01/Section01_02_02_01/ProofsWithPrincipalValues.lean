module

public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Toolkit.WrittenReciprocalCharts
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules029To033AndVersion4_16Rules003To004
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Rules of section 01.02.02.01 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_complex :
    rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

section WrittenReciprocalSelectors

open OSR.Toolkit.WrittenReciprocalCharts
open scoped OSR.Toolkit.WrittenReciprocalCharts
open OSR.Toolkit.AffineDegreeDropReciprocal (discriminant hasDiscriminant)

local notation "v" => Expr.var
local notation "z" => Expr.int
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local notation "sqₑ" => fun u => Expr.pow u (z 2)

/-- The nested-root result on the published source selectors. -/
def rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion with
    id := rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    conditions := [hasDiscriminant, .gt (z 0) discriminant] }

private theorem sample_2 : (CoverageReading.complex .none).SourceAt rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted degreeDropWitness 1 := by
  constructor
  · intro test ht
    simp only [rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> read_written_reciprocal_quartic [and_true]
  · filter_upwards [quadratic_source_near] with t ht
    read_written_reciprocal_quartic [rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion, ht]

/-- The result's nested roots are undefined at a locally regular quadratic source. -/
theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted) rfl ?_
    degreeDropWitness 1 sample_2.1 sample_2.2 ?_
  · intro i hi
    simp [rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro Φ
    read_written_reciprocal_quartic [rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion]

def rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByCompletingSquare : CalculusRule :=
  chart rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted "integration.rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByCompletingSquare" (z 1) true

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByCompletingSquare_holds_complex :
    rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByCompletingSquare.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    CompletedSquareReciprocal.quartic_reduction (InterpretationLaws.turned_of_pos _ h0 h1) (z 1)

def rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByDegreeDrop : CalculusRule :=
  chart rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted "integration.rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByDegreeDrop" (z 1) false

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByDegreeDrop_holds_complex :
    rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByDegreeDrop.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    AffineDegreeDropReciprocal.lower (InterpretationLaws.turned_of_pos _ h0 h1)
      (z 1) CompletedSquareReciprocal.quarticY CompletedSquareReciprocal.quarticY₂

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByCompletingSquare, rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionByDegreeDrop] .complex :=
  covers (by simp [rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansionAsPrinted]) rfl (fun _ _ h => h) ⟨rfl, rfl⟩ sample_2

end WrittenReciprocalSelectors

end OSR.Rubi
