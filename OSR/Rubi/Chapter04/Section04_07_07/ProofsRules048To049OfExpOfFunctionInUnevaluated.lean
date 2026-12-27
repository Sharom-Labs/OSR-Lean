module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules048To050
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.heads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.heads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
