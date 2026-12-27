module

public import Mathlib.Data.Real.Basic
public import OSR.Toolkit.RubiProvenance
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules001To048AndUnreleasedRules025To040AndVersion4_16Rules007To018
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsPolynomialCoefficients

@[expose] public section

/-!
# Rules of section 1.2.2.7 with principal values, from the laws near a point

The proofs from the laws near a point hold for the turned branch too (`InterpretationLawsNearPoint.turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_with_principal_values :
    rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)

theorem rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)

theorem rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_with_principal_values :
    rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion.heads]) _ rfl)

theorem rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_with_principal_values :
    rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsWithPrincipalValuesWithHeads rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.turned E h0 h1)
        (hE Heads.isPolynomial (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)
        (hE Heads.polynomialDegree (by simp [rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads]) _ rfl)

end OSR.Rubi
