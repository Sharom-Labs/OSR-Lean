module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsScaledMonomialRatios

@[expose] public section
noncomputable section

/-! # Full-domain monomial quotients for the remaining scaled binomials -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:70"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := []
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:71"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := []
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:98"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := []
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:99"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := []
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule102XPowerOverBinomialRewriting with
  id := "integration.rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:79"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := []
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio.HoldsForAllExponents .real :=
  scaled_monomial_ratio_holds InterpretationLaws.real (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.real (NonintegerPowerImpliesAllPowers.realWithHeads _)

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  scaled_monomial_ratio_holds InterpretationLaws.complex (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.complex (NonintegerPowerImpliesAllPowers.complexWithHeads _)

def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:74"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := []
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real : rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio_holds_complex : rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:75"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := []
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_off_all_cuts

end OSR.Rubi
