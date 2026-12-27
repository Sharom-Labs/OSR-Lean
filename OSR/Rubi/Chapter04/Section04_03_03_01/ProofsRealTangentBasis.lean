module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules017To032
public import OSR.Toolkit.RealTangentBasis
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Expand a linear tangent factor in the real basis `1, tan θ` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

open RealTangentBasis

/-- Separate the constant and tangent terms without complex coefficients. -/
def rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis : CalculusRule :=
  { chart rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion weights "A" "B" with
    id := "integration.rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis" }

def rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis_holds_real :
    rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansion true

private theorem real_basis_instance_17 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  dsimp only [rubi04_03_03_01Rule017TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis]
  read_tangent_basis
  norm_num [RealPowerIsDefined]

/-- Separate the constant and tangent terms without complex coefficients. -/
def rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis : CalculusRule :=
  { chart rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion weights "A" "B" with
    id := "integration.rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis" }

def rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis_holds_real :
    rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansion true

private theorem real_basis_instance_32 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  dsimp only [rubi04_03_03_01Rule032TwoPowersOfLinearInTanTimesLinearInTanExpansionRealBasis]
  read_tangent_basis
  norm_num [RealPowerIsDefined]

end OSR.Rubi
