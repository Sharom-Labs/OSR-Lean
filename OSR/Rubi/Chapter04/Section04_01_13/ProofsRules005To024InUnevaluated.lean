module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules005To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated.heads rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated.heads rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated.heads rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated.heads rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.heads rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.heads rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.heads rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.heads rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
