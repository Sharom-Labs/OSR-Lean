module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules025To036OfXPowerTimesQuadraticBinomialTimesQuarticPower
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.TrinomialProducts
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction with
    id := "integration.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

private def rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1 : CalculusRule where
  id := "integration.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "p", "m"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 18304
  description := "RUBI 1.2.2.4 #34"
  provenance := OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests.provenance

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.body
      rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.result rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, ha, -, -, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_binomial a c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

private theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi
