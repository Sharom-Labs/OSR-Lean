module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

/-! # Reorder the algebraic and inverse-angle weights without selection tests -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The integrand is a permutation of the original factors. -/
def rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests : CalculusRule :=
  { rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting with
    id := "integration.rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests"
    conditions := []
    description := "Reorder the original factors at arbitrary exponents" }

private theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests, rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting] at hF ⊢
  read_rule at hF ⊢
  exact ⟨by tauto, by ring⟩

theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests_holds_real :
    rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests_holds_of_laws .real

theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests_holds_complex :
    rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithoutSelectionTests_holds_of_laws .complex

end OSR.Rubi
