module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated.heads rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated.heads rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated.heads rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated.heads rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated.heads rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated.heads rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated.heads rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated.heads rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated.heads rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated.heads rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated.heads rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated.heads rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
