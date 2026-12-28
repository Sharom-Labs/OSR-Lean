module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules055To064OfXPowerAndBinomialPowerOverBinomialOrTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Rewrites using the same monomial exponent in the written reciprocal -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal integrand only needs the written exponent balance. -/
def rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance : CalculusRule :=
  { rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewriting with
    id := "integration.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:59"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance, rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]

section

open Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.conditions
      OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.body OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.result
      OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance, OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewriting] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  subst he1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]

theorem rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_real : OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_complex : OSR.Rubi.rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule063XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex


end

/-- The reciprocal integrand only needs the written exponent balance. -/
def rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance : CalculusRule :=
  { rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewriting with
    id := "integration.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:60"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance, rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]

section

open Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.conditions
      OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.body OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.result
      OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance, OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewriting] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  have he1 := hcs
  subst he1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]

theorem rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_real : OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_complex : OSR.Rubi.rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule064XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex


end

end OSR.Rubi
