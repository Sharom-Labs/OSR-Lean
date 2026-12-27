module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules048To050
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules038To047
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.BracketMoves

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated.heads rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated.heads rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.heads], fun _ _ => mul_assoc_integral (by decide)⟩

end

end OSR.Rubi
