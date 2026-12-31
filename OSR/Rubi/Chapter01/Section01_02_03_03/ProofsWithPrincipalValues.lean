module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRule032
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules024To033
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRule032BinomialPowerOverTrinomialExpansion
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules024To033OfBinomialByExpansion
import OSR.Toolkit.WrittenReciprocalCharts

@[expose] public section

/-!
# Rules of section 01.02.03.03 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex :
    rubi01_02_03_03Rule021BinomialOverBinomialExpansion.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients_holds_complex :
    rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

section WrittenReciprocalSelectors

open OSR.Toolkit.WrittenReciprocalCharts
open scoped OSR.Toolkit.WrittenReciprocalCharts
open OSR.Toolkit.AffineDegreeDropReciprocal (discriminant hasDiscriminant)

local notation "v" => Expr.var
local notation "z" => Expr.int
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local notation "sqₑ" => fun u => Expr.pow u (z 2)

/-- The published negative discriminant product supplies the nonzero normalization. -/
def rubi01_02_03_03Rule021BinomialOverBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_03_03Rule021BinomialOverBinomialExpansion with
    id := rubi01_02_03_03Rule021BinomialOverBinomialExpansion.id ++ "AsPrinted"
    conditions := [.eq (v "n2") (z 2 *ₑ v "n"),
      .ne (v "c" *ₑ sqₑ (v "d") +ₑ v "a" *ₑ sqₑ (v "e")) (z 0),
      .gt (z 0) (v "a" *ₑ v "c"), .int (v "n")] }

/-- The variable order causes no additional restriction beyond the written tests. -/
theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_03Rule021BinomialOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine reduction_under_written_tests (r := rubi01_02_03_03Rule021BinomialOverBinomialExpansion)
    (cs := rubi01_02_03_03Rule021BinomialOverBinomialExpansionAsPrinted.conditions)
    rfl (fun env hs cond hm => ?_) rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex
  simp only [rubi01_02_03_03Rule021BinomialOverBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hs _ (by simp [rubi01_02_03_03Rule021BinomialOverBinomialExpansionAsPrinted])
  · apply root_guard_of_product env "a" "c" (-1) (by norm_num)
    have hn := hs (.gt (z 0) (v "a" *ₑ v "c")) (by simp [rubi01_02_03_03Rule021BinomialOverBinomialExpansionAsPrinted])
    simpa only [evalWithPowers, Int.cast_zero] using hn.2.2

end WrittenReciprocalSelectors

end OSR.Rubi
