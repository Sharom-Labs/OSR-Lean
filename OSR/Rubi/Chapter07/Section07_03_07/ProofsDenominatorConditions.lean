module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.3.7 #5 and #6 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus Filter Topology
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.7 #5, with the conditions on its denominators only: only `m ≠ -1` is left. -/
def rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions : CalculusRule := { rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction with
  id := rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.7 #5, with the conditions on its denominators only"
  conditions := [.ne (.var "m") (.int (-1))] }

theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions.conditions
      rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions.body rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions.result
      rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions, rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh (a + b * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : 1 + (-(a + b * W5) ^ 2) = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions_holds_real : rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions_holds_complex : rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- Rubi 4.17.3.0 7.3.7 #6, with the conditions on its denominators only: only `m ≠ -1` is left. -/
def rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions : CalculusRule := { rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction with
  id := rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.7 #6, with the conditions on its denominators only"
  conditions := [.ne (.var "m") (.int (-1))] }

theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions.conditions
      rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions.body rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions.result
      rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions, rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  have hn1 := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi] with x hba hbb hbc hbd hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => (a + b * P.pow v n)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    ((((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _).fun_inv hbc0))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  have hfa1 : 1 + (-(a + b * W5)⁻¹ ^ 2) = (1 + (-(a + b * W5) ^ 2)) * (-((a + b * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(a + b * W5) ^ 2) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(a + b * W5) ^ 2) = zW at *
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions_holds_real : rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions_holds_complex : rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule006XPowerTimesArccothOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
