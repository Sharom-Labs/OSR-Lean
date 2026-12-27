module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules037To048OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules049To060OfXPowerTimesQuadraticBinomialPowerOverQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

namespace OSR.Rubi
open OSR.Calculus

/-- The formula on a chart without the old selection tests. -/
def rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := "integration.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

end OSR.Rubi

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus

private def rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1 : CalculusRule :=
  { rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.body
        rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, -, -, -, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 h2 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

private theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .real :=
  rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

private theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

namespace OSR.Rubi
open OSR.Calculus

/-- The formula on a chart without the old selection tests. -/
def rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

end OSR.Rubi

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

private def rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1 : CalculusRule :=
  { rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1.body
        rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, -, -, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 h2 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

private theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .real :=
  rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

private theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

namespace OSR.Rubi
open OSR.Calculus

/-- The formula on a chart without the old selection tests. -/
def rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := "integration.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

end OSR.Rubi

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

private def rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1 : CalculusRule :=
  { rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.body
        rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, -, hn2, -, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 h2 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

private theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .real :=
  rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

private theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.conditions := by
  norm_num [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithFewerSelectionTests, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi
