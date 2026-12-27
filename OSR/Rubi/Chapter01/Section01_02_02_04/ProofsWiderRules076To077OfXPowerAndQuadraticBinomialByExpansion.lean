module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules076To077OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules073To084OfXPowerTimesQuarticPowerOverQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsUnreleasedRules090To091AndVersion4_16Rule055WithPowersOfXAndQuadraticBinomialByExpansion
import OSR.Toolkit.General
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

namespace OSR.Rubi
open OSR.Calculus

/-- The formula on a chart without the old selection tests. -/
def rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

end OSR.Rubi

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus

private def rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1 : CalculusRule :=
  { rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.body
        rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, -, hn2, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬(f) ^ 4 = 0 := by grind
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 h2 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 4) = P.pow (f * t) m * (f * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 4) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

private theorem rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

private theorem rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi
