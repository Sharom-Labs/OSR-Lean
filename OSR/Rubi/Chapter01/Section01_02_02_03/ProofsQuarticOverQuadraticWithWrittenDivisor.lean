module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Quartic over quadratic with a nonzero leading denominator coefficient -/

namespace OSR.Rubi

open OSR.Calculus

/-- The formula on a chart without the old selection tests. -/
def rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:32"
    conditions := [.ne (.var "e") (.int 0)] }

end OSR.Rubi

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.conditions
      rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.body
        rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.result
      rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn3 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 h2 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_real : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .real
  :=
  rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

private theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_off_all_cuts : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_complex : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_off_all_cuts

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun k => if k = "p" then (-1/2) else 1
    (∀ c ∈ rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c) ∧
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.varyingVariables env rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ (∀ c ∈ rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c) := by
  have hhalf : (2 : ℂ) ^ (-1 : ℂ) = (1 / 2 : ℂ) := by rw [Complex.cpow_neg, Complex.cpow_one]; norm_num
  norm_num [hhalf, rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    ConditionHoldsWithPowers, intValue?_eq_some_iff, zpow_neg, zpow_one] <;> first
    | exact ⟨0, by norm_num⟩
    | (intro h; exact (h ⟨0, by norm_num⟩).elim)
    | (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
    | skip

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "p" then (-1/2) else 1
    AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    ConditionHoldsWithPowers, intValue?_eq_some_iff, zpow_neg, zpow_one] <;> first
    | exact ⟨0, by norm_num⟩
    | (intro h; exact (h ⟨0, by norm_num⟩).elim)
    | (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
    | skip

end OSR.Rubi
