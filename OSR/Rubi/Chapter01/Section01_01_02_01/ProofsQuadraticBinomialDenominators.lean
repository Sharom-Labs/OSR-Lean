module

public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
public import OSR.FractionalPower.Toolkit
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.Algebraic


@[expose] public section

/-! # Quadratic binomial rules: only the denominators matter -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly : CalculusRule := { rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:5"
  conditions := [] }

def rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly : CalculusRule := { rubi01_01_02_01Rule005QuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:5"
  conditions := [.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int 0)] }

def rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly : CalculusRule := { rubi01_01_02_01Rule009QuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:9"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly : CalculusRule := { rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:44"
  conditions := [.ne (.var "v1") (.int 0)] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

set_option linter.unusedSimpArgs false

theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly.conditions
      rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly.body rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly.result
      rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly, rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly_holds_real :
    rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly_holds_complex :
    rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly.HoldsForAllExponents .complex :=
  rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The recurrence uses only the denominator shown in its condition. -/
theorem rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly.conditions rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly.body
      rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly.result rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly, rubi01_01_02_01Rule005QuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have h2 := hcs
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨hF.mono fun x h => K.defined_add_neg_one h, fun Φ h1 => ⟨⟨hF, Or.inl h2⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hF.self_of_nhds)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one p hF0]
  generalize hs : 2 * p + 1 = s at h2 ⊢
  generalize hz : a + b * t ^ 2 = z at hF0 ⊢
  field_simp
  subst hz hs
  ring

theorem rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly_holds_real :
    rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly_holds_complex :
    rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly.HoldsForAllExponents .complex :=
  rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The recurrence uses only the denominator shown in its condition. -/
theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly.conditions rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly.body
      rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly.result rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly, rubi01_01_02_01Rule009QuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, h2⟩ := hcs
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨hFi, fun Φ h1 => ⟨⟨hFi, Or.inl ⟨ha, h2⟩⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hFi.self_of_nhds)).mul_const _).neg.add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  field_simp
  ring

theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly_holds_real :
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly_holds_complex :
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly.HoldsForAllExponents .complex :=
  rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "v0" "v1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

theorem rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "v0" "v1" rfl rfl (List.mem_of_getElem? (i := 0) rfl)

private def denominatorSampleEnv {𝕜 : Type} [Field 𝕜] (p : 𝕜) : String → 𝕜
  | "p" => p
  | "v0" => 0
  | _ => 1

private def DenominatorSample {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (p : 𝕜) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (denominatorSampleEnv p) c) ∧
    DefinedWithPowers I P (denominatorSampleEnv p) r.body

private theorem denominator_samples {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    [CharZero 𝕜] (h1 : ∀ p, P.powDefined 1 p) (h2 : ∀ p, P.powDefined 2 p)
    (hv : ∀ p, P.pow 1 p = 1) :
    DenominatorSample I P (-4) rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly ∧
    DenominatorSample I P (-5) rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly ∧
    DenominatorSample I P 5 rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly ∧
    DenominatorSample I P 0 rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly := by
  norm_num [DenominatorSample, denominatorSampleEnv, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, h1, h2, hv,
    rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly, rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated,
    rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly, rubi01_01_02_01Rule005QuadraticBinomialPowerReduction,
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly, rubi01_01_02_01Rule009QuadraticBinomialPowerReduction,
    rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly, rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution]

/-- All four rules apply outside the original conditions, at x = 1. -/
example :
    DenominatorSample FieldInterpretation.real PowerExtension.real (-4) rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly ∧
    DenominatorSample FieldInterpretation.real PowerExtension.real (-5) rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly ∧
    DenominatorSample FieldInterpretation.real PowerExtension.real 5 rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly ∧
    DenominatorSample FieldInterpretation.real PowerExtension.real 0 rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly :=
  denominator_samples (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num))
    Real.one_rpow

example :
    DenominatorSample FieldInterpretation.complex PowerExtension.complex (-4) rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedDenominatorOnly ∧
    DenominatorSample FieldInterpretation.complex PowerExtension.complex (-5) rubi01_01_02_01Rule005QuadraticBinomialPowerReductionDenominatorOnly ∧
    DenominatorSample FieldInterpretation.complex PowerExtension.complex 5 rubi01_01_02_01Rule009QuadraticBinomialPowerReductionDenominatorOnly ∧
    DenominatorSample FieldInterpretation.complex PowerExtension.complex 0 rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitutionDenominatorOnly :=
  denominator_samples (fun _ => Or.inl (by norm_num [Complex.slitPlane]))
    (fun _ => Or.inl (by norm_num [Complex.slitPlane])) Complex.one_cpow

end OSR.Rubi
