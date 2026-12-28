module
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rules014To018WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Affine partial fractions at arbitrary exponents -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The formula without the original selection tests. -/
def rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate with
    id := "integration.rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:16"
    conditions := [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate with
    id := "integration.rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:15"
    conditions := [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.conditions
      rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.body
        rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.result
      rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize P.pow (e + f * t) p = W1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_real : rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_complex : rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.conditions
      rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.body
        rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.result
      rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize P.pow (e + f * t) p = W1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_real : rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_complex : rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "d" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate.conditions := by
  norm_num [rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  exact ⟨0, by norm_num⟩

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "d" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.conditions := by
  norm_num [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
