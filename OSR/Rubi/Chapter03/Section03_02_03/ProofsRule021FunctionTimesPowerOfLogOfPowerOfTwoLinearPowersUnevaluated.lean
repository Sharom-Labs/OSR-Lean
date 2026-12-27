module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRule021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated.heads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated.heads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
