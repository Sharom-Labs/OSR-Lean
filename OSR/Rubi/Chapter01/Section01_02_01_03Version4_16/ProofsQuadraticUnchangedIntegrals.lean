module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BracketMoves

@[expose] public section
noncomputable section

/-! # Rotating affine and quadratic factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- RUBI v4.16 #54: moving the quadratic factor preserves the integrand. -/
def rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation : CalculusRule := { rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:54"
  conditions := [] }

private theorem rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation.conditions
      rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation.body rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation.result rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation.integrals := by
  apply OSR.Toolkit.same_integral (by decide)
  intro env h
  simp only [rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation, rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewriting, DefinedWithPowers, evalWithPowers] at h ⊢
  exact ⟨⟨h.2, h.1⟩, mul_comm _ _⟩

theorem rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation_holds_real : rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation_holds_complex : rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule054LinearPowerTimesLinearTimesQuadraticPowerRewritingByFactorRotation_holds_of_laws FieldInterpretation.complex PowerExtension.complex

/-- RUBI v4.16 #55: moving the quadratic factor preserves the integrand. -/
def rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation : CalculusRule := { rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:55"
  conditions := [] }

private theorem rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation.conditions
      rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation.body rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation.result rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation.integrals := by
  apply OSR.Toolkit.same_integral (by decide)
  intro env h
  simp only [rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation, rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers] at h ⊢
  exact ⟨⟨h.2, h.1⟩, mul_comm _ _⟩

theorem rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation_holds_real : rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation_holds_complex : rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule055LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingByFactorRotation_holds_of_laws FieldInterpretation.complex PowerExtension.complex

end OSR.Rubi
