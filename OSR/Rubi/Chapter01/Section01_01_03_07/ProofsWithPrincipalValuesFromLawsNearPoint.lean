module

public import Mathlib.Data.Real.Basic
public import OSR.Toolkit.RubiProvenance
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsCubicPartialFractionsWithDefinedRoot
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048 -- shake: keep
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules017To019OfPolynomialAndCubicBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules020To022OfPolynomialAndCubicBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules023To027OfPolynomialAndCubicBinomialByExpansion
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules002To048OfPolynomialByRewriting

@[expose] public section

/-!
# Rules of section 1.1.3.7 with principal values, from the laws near a point

The proofs from the laws near a point hold for the turned branch too (`InterpretationLawsNearPoint.turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion.heads]) _ rfl)

theorem rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion.heads]) _ rfl)

theorem rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion.heads]) _ rfl)

theorem rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion.heads]) _ rfl)

theorem rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_complex :
    rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl)

theorem rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_complex :
    rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl)

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_complex :
    rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion.heads]) _ rfl)

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_complex :
    rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_complex :
    rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion.heads]) _ rfl)

end OSR.Rubi
