module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Release quartic over quadratic with written divisor -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:37"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions
      OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.result
      OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn2 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_real : OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_complex : OSR.Rubi.rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:38"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions
      OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.result
      OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_real : OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_complex : OSR.Rubi.rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
