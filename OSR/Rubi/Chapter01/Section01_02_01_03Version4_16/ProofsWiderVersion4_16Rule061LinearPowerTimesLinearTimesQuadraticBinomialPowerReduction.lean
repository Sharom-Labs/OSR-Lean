module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.SymDeriv
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

private def rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1 : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.var "e")) (.var "g")) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 4))) (.var "x")))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 18634
  description := "RUBI 1.2.1.3 #61"
  provenance := OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.provenance

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, -, -, -, ha, hc, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ hΦ => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  have h := ((((hasDerivAt_pow_add_one K (f := fun v => d + e * v) hD0 (hasDerivAt_line d e t)).mul
    (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).mul
      (hasDerivAt_line (f * a * c * e + -(a * g * c * d)) (c * (c * d * f + a * e * g))
        t)).const_mul (-(2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp) hr)
  generalize (2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  linear_combination (-((f + g * t) * U * W)) * hk0

private theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi
