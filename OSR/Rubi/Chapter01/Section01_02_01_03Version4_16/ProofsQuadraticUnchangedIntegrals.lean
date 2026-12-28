module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
import OSR.FractionalPower.PrincipalValues.Transfer

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import OSR.Toolkit.BracketMoves

@[expose] public section
noncomputable section

/-! # Unchanged integrals with affine and quadratic factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- RUBI v4.16 #3: the unevaluated result has the same integrand. -/
def rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:3"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.conditions
      rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.body rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.result
      rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors, rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_real : rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_complex : rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- RUBI v4.16 #4: the unevaluated result has the same integrand. -/
def rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:4"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.conditions
      rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.body rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.result
      rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors, rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_real : rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_complex : rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- RUBI v4.16 #9: the unevaluated result has the same integrand. -/
def rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:9"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.conditions
      rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.body rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.result
      rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors, rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_real : rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_complex : rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- RUBI v4.16 #10: the unevaluated result has the same integrand. -/
def rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:10"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.conditions
      rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.body rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.result
      rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors, rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_real : rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_complex : rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- RUBI v4.16 #38: the unevaluated result has the same integrand. -/
def rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:38"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors.conditions
      rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors.body rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors.result
      rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors, rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors_holds_real : rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors_holds_complex : rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- RUBI v4.16 #39: the unevaluated result has the same integrand. -/
def rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:39"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors.conditions
      rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors.body rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors.result
      rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors, rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_real : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_complex : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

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
