module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules055To061
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated.heads rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated.heads rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated.heads rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated.heads rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
