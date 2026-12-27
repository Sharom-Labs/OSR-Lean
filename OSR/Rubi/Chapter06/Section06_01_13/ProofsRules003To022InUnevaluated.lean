module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules003To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated.heads rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated.heads rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule003PowerOfSinhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated.heads rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated.heads rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule004PowerOfCoshOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.heads rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.heads rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule021LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.heads rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.heads rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule022LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
