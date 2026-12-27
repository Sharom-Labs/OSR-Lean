module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_03_12.StatedRules001To008
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated.heads rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated.heads rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule001PowerOfTanhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated.heads rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated.heads rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule002PowerOfCothOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated.heads rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated.heads rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule007LinearPowerTimesPowerOfTanhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated.heads rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated.heads rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule008LinearPowerTimesPowerOfCothOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
