module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonintegerFractions

@[expose] public section
noncomputable section

/-! # Cubic binomial partial fractions with nonzero determinant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The splitting identity needs only the nonzero denominator, not the opposite-slope equation. -/
def rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant : CalculusRule := { rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansion with
  id := "integration.rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:32"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant.conditions
      rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant.body rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant.result
      rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant, rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_two_thirds I, Toolkit.not_exists_toInt_one_third I, false_or] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 3) (3⁻¹) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (1) (3⁻¹) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 3) (2 * 3⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 3) (2 * 3⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x ^ 3 = 0 ∨ P.powDefined (c + d * x ^ 3) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow (a + b * t ^ 3) (3⁻¹) = (P.pow (a + b * t ^ 3) (2 * 3⁻¹))⁻¹ * (a + b * t ^ 3) :=
    by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (1) (3⁻¹) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 3) (2 * 3⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 3) (3⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 3 = z1 at *
  generalize hz4 : c + d * t ^ 3 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz4
  ring

theorem rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant_holds_real : rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant_holds_complex : rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end OSR.Rubi
