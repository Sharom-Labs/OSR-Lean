module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules005To034
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated.heads rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated.heads rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated.heads rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated.heads rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
