module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRules005To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_04_02Rule005BinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule005BinomialPowerUnevaluated.heads rubi01_04_02Rule005BinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule005BinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule005BinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule005BinomialPowerUnevaluated.heads rubi01_04_02Rule005BinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule005BinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated.heads rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated.heads rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule007TwoBinomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule007TwoBinomialPowersUnevaluated.heads rubi01_04_02Rule007TwoBinomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule007TwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule007TwoBinomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule007TwoBinomialPowersUnevaluated.heads rubi01_04_02Rule007TwoBinomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule007TwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated.heads rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated.heads rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule009ThreeBinomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule009ThreeBinomialPowersUnevaluated.heads rubi01_04_02Rule009ThreeBinomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule009ThreeBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule009ThreeBinomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule009ThreeBinomialPowersUnevaluated.heads rubi01_04_02Rule009ThreeBinomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule009ThreeBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated.heads rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated.heads rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule018TrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule018TrinomialPowerUnevaluated.heads rubi01_04_02Rule018TrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule018TrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule018TrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule018TrinomialPowerUnevaluated.heads rubi01_04_02Rule018TrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule018TrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule021TwoBinomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule021TwoBinomialPowersUnevaluated.heads rubi01_04_02Rule021TwoBinomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule021TwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule021TwoBinomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule021TwoBinomialPowersUnevaluated.heads rubi01_04_02Rule021TwoBinomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule021TwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated.heads rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated.heads rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated.heads rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated.heads rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule026PowerOfXPowerSumUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule026PowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule026PowerOfXPowerSumUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule026PowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule026PowerOfXPowerSumUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule026PowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule026PowerOfXPowerSumUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule026PowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
