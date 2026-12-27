module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rewriting powers of cosine using the sine-square identity -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written sine-square rewrite without order selection tests. -/
def rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests : CalculusRule := { rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests"
  conditions := [] }

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.conditions rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.body
      rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.result rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.integrals := by
  intro env _ t hF
  simp [rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests, rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_two] at *
  refine ⟨hF, fun Φ h => h.congr_deriv ?_⟩
  have hc := trig.2.2 (env "e" + env "f" * t)
  have hh : I.cos (env "e" + env "f" * t) ^ 2 = 1 + -1 * I.sin (env "e" + env "f" * t) ^ 2 := by
    linear_combination hc
  rw [hh]
  ring

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_real : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_complex : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written sine-square rewrite without order selection tests. -/
def rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests : CalculusRule := { rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests"
  conditions := [] }

theorem rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests.conditions rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests.body
      rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests.result rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests.integrals := by
  intro env _ t hF
  simp [rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests, rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_two] at *
  refine ⟨hF, fun Φ h => h.congr_deriv ?_⟩
  have hc := trig.2.2 (env "e" + env "f" * t)
  have hh : I.cos (env "e" + env "f" * t) ^ 2 = 1 + -1 * I.sin (env "e" + env "f" * t) ^ 2 := by
    linear_combination hc
  rw [hh]
  ring

theorem rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests_holds_real : rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests_holds_complex : rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
