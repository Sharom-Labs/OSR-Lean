module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules001To018OfPowersOfFresnelSAndFresnelC
public import OSR.Rubi.Chapter08.Section08_02.StatedRules019To034OfExpSinOrCosTimesPowersOfFresnelSAndFresnelC
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi08_02Rule005FresnelSPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule005FresnelSPowerUnevaluated.heads rubi08_02Rule005FresnelSPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule005FresnelSPowerUnevaluated.heads, Heads.fresnelS], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule005FresnelSPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule005FresnelSPowerUnevaluated.heads rubi08_02Rule005FresnelSPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule005FresnelSPowerUnevaluated.heads, Heads.fresnelS], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule006FresnelCPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule006FresnelCPowerUnevaluated.heads rubi08_02Rule006FresnelCPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule006FresnelCPowerUnevaluated.heads, Heads.fresnelC], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule006FresnelCPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule006FresnelCPowerUnevaluated.heads rubi08_02Rule006FresnelCPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule006FresnelCPowerUnevaluated.heads, Heads.fresnelC], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated.heads rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated.heads, Heads.fresnelS], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated.heads rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated.heads, Heads.fresnelS], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated.heads rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated.heads, Heads.fresnelC], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated.heads rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated.heads, Heads.fresnelC], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads, Heads.fresnelS], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads, Heads.fresnelS], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads, Heads.fresnelC], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads, Heads.fresnelC], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
