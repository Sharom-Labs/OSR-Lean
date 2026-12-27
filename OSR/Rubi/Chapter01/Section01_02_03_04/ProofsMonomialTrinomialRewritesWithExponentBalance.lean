module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Monomial trinomial rewrites with exponent balance -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula at the written exponent balance. -/
def rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance : CalculusRule :=
  { rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:73"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.conditions
      OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.body OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.result
      OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance, OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_

  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_real : OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_complex : OSR.Rubi.rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance, rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula at the written exponent balance. -/
def rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:69"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.conditions
      OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.body OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.result
      OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance, OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_

  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_real : OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.HoldsForAllExponents .real :=
  rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_complex : OSR.Rubi.rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions := by
  norm_num [rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithExponentBalance, rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
