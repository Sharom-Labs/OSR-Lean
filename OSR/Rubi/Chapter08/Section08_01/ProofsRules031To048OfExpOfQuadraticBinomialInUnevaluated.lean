module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules025To048OfExpTimesPowersOfErfErfcAndErfi
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
