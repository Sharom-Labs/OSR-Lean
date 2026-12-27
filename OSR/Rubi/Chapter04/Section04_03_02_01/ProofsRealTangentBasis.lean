module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules020To060
public import OSR.Toolkit.RealTangentBasis
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Expand a linear tangent factor in the real basis `1, tan θ` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit


open RealTangentBasis

/-- Separate the constant and tangent terms without complex coefficients. -/
def rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis : CalculusRule :=
  { chart rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion weight "c" "d" with
    id := "integration.rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis" }

def rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis_holds_real :
    rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion false

private theorem real_basis_instance_20 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  dsimp only [rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansionRealBasis]
  read_tangent_basis
  norm_num [RealPowerIsDefined]

end OSR.Rubi
