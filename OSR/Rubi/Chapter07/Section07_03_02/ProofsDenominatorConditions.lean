module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.ProofsRule006PowerOfLinearInArccothOfXPowerOverXSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.3.2 #6, #7 and #8 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Rubi 4.17.3.0 7.3.2 #6, with the conditions on its denominators only: only `n ≠ 0` is left. -/
def rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions : CalculusRule := { rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate with
  id := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.2 #6, with the conditions on its denominators only"
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions.conditions
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions.result
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions.integrals rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  have hn1 := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end

section

open OSR OSR.Calculus Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Rubi 4.17.3.0 7.3.2 #7, with the conditions on its denominators only: only `m ≠ -1` is left. -/
def rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions : CalculusRule := { rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction with
  id := rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.2 #7, with the conditions on its denominators only"
  conditions := [.ne (.var "m") (.int (-1))] }

theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions.conditions
      rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions.body rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions.result
      rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions, rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  have hn1 := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * P.pow v n)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p / (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp4 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7) ^ 2) = 1 + (-(c ^ 2 * W7 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions_holds_real : rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions_holds_complex : rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end

section

open OSR OSR.Calculus Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower

/-- Rubi 4.17.3.0 7.3.2 #8, with the conditions on its denominators only: only `m ≠ -1` is left. -/
def rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions : CalculusRule := { rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction with
  id := rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.2 #8, with the conditions on its denominators only"
  conditions := [.ne (.var "m") (.int (-1))] }

theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions.conditions
      rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions.body rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions.result
      rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions, rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  have hn1 := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * P.pow x n)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbdi] with x hba hbb hbc hbd hbe hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbe0 := K.ne_zero _ _ hbe
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * P.pow v n)⁻¹))
    hbe.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_inv (by grind))).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh
    ((c * P.pow t n)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp4 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W7 ^ 2))) * (-((c * W7) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W7 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions_holds_real : rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions_holds_complex : rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end

end OSR.Rubi
