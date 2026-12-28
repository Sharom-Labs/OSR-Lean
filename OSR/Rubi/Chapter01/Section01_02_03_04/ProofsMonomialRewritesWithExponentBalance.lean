module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules045To054OfXPowerAndBinomialPowerOverBinomialOrTrinomial
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules055To064OfXPowerAndBinomialPowerOverBinomialOrTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Monomial rewrites with exponent balance -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula at the written exponent balance. -/
def rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance : CalculusRule :=
  { rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting with
    id := "integration.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:43"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.conditions
      OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.body OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.result
      OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance, OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz6 : a + b * W4 + c * W3 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_real : OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_complex : OSR.Rubi.rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance, rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula at the written exponent balance. -/
def rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance : CalculusRule :=
  { rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting with
    id := "integration.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:44"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.conditions
      OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.body OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.result
      OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance, OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz5 : a + c * W3 = z5 at *
  field_simp

theorem rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_real : OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_complex : OSR.Rubi.rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewritingWithExponentBalance, rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula at the written exponent balance. -/
def rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance : CalculusRule :=
  { rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewriting with
    id := "integration.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:57"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.conditions
      OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.body OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.result
      OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance, OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewriting] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz6 : a + b * W4 + c * W3 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_real : OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_complex : OSR.Rubi.rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewritingWithExponentBalance, rubi01_02_03_04Rule061XPowerTimesBinomialPowerOverTrinomialRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
