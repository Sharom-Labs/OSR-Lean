module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules015To028OfLinearPowerByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

/-!
# Reductions without the selection tests

Rubi 4.17.3.0 6.7.9 #7, #15 and #16 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Rubi 4.17.3.0 6.7.9 #7, without its selection tests: only `a^2 + b^2 = 0` is left. -/
def rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions : CalculusRule := { rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion with
  id := rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 6.7.9 #7, without its selection tests"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions.conditions
      rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions.body rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions.result
      rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions, rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  have he1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (c + d * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (c + d * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.cosh (c + d * t)) n /
    (I.fn UnaryOperation.cosh (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (I.fn UnaryOperation.cosh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions_holds_complex : rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- Rubi 4.17.3.0 6.7.9 #15, without its selection tests: only `a^2 + b^2 = 0` is left. -/
def rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions : CalculusRule := { rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion with
  id := rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 6.7.9 #15, without its selection tests"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions.conditions
      rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions.body rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions.result
      rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions, rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  have he1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (c + d * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (c + d * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdftanh := hbb.mono fun x h => fc.tanh_of _ (fc.sech_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sech (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.sech (c + d * t)) n *
    (I.fn UnaryOperation.sech (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sech (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.sech (c + d * t)) n *
    (I.fn UnaryOperation.sech (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions_holds_complex : rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionWithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Rubi 4.17.3.0 6.7.9 #16, without its selection tests: only `a^2 - b^2 = 0` is left. -/
def rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions : CalculusRule := { rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion with
  id := rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 6.7.9 #16, without its selection tests"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions.conditions
      rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions.body rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions.result
      rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions, rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcoth := hb2.mono fun x h => fc.coth_of _ (fc.csch_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csch (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.csch (c + d * t)) n *
    (I.fn UnaryOperation.csch (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.csch (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.csch (c + d * t)) n *
    (I.fn UnaryOperation.csch (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions_holds_real : rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions_holds_complex : rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule016LinearPowerTimesCschPowerOverLinearInCoshExpansionWithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
