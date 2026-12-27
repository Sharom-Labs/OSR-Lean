module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated.heads rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated.heads rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
