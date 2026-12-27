module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules002To003
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated.heads rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated.heads rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
