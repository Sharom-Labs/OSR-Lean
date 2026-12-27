module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests"
    conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus

private def rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1 : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.body
        rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, -, -, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 h2 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

private theorem rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .real
  :=
  rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

private theorem rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
  intro z h
  have hr := congrArg Complex.re h
  norm_num [Complex.div_re] at hr
  have hh : (2 : ℝ) * (z : ℝ) = 3 := by linarith
  exact (by omega : 2 * z ≠ 3) (by exact_mod_cast hh)

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
  intro z h
  have hh : (2 : ℝ) * (z : ℝ) = 3 := by linarith
  exact (by omega : 2 * z ≠ 3) (by exact_mod_cast hh)

end OSR.Rubi
