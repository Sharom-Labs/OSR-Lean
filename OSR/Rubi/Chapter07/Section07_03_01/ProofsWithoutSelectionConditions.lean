module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01.StatedRules001To010
import OSR.FractionalPower.PrincipalValues.Transfer

/-!
# Reductions without the selection tests

Rubi 4.17.3.0 7.3.1 #1 and #2 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Rubi 4.17.3.0 7.3.1 #1, without its selection tests: no condition is left. -/
def rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions : CalculusRule := { rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction with
  id := rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.1 #1, without its selection tests"
  conditions := [] }

theorem rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions.conditions
      rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions.body rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions.result
      rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions, rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * P.pow x n)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * P.pow v n)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p / (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp2 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hfa1 : 1 + (-(c * W4) ^ 2) = 1 + (-(c ^ 2 * W4 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W4 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions_holds_real : rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions_holds_complex : rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReductionWithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- Rubi 4.17.3.0 7.3.1 #2, without its selection tests: no condition is left. -/
def rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions : CalculusRule := { rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction with
  id := rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.1 #2, without its selection tests"
  conditions := [] }

theorem rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions.conditions
      rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions.body rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions.result
      rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions, rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * P.pow x n)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * P.pow v n)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_inv (by grind))).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh
    ((c * P.pow t n)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp2 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hfa1 : 1 + (-(c * W4)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W4 ^ 2))) * (-((c * W4) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W4 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W4 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp
  subst hz6
  grind

theorem rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions_holds_real : rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions_holds_complex : rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReductionWithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
