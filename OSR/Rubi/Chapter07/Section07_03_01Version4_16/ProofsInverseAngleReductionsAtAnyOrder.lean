module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01Version4_16.StatedVersion4_16Rules001To177
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Inverse hyperbolic tangent and cotangent reductions at arbitrary orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder : CalculusRule :=
  { rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:2"
    conditions := [] }

private theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.conditions
      rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.body rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.result
      rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder, rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbi hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp; ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp
  subst hz5
  grind

theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder_holds_real : rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder_of_laws .real .real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder_holds_complex : rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder_of_laws .complex .complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder : CalculusRule :=
  { rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction with
    id := "integration.rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:7"
    conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

private theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.conditions
      rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.body rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.result
      rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder, rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder_holds_real : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder_of_laws .real .real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder_holds_complex : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder_of_laws .complex .complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder : CalculusRule :=
  { rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:8"
    conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

private theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.conditions
      rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.body rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.result
      rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder, rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp; ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder_holds_real : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder_of_laws .real .real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder_holds_complex : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder_of_laws .complex .complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Real or complex sample with a reciprocal or direct arctanh argument near 1/4. -/
def inverseAngleOrderSample {K : Type} [Field K] (reciprocal : Bool) (s : String) : K :=
  if s = "p" then -1/2 else if s = "m" then 1/2 else if s = "b" then 0
  else if s = "c" then (if reciprocal then 4 else 1/4) else 1

theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder_instance_real :
    (∀ c ∈ rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.conditions, ConditionHoldsWithPowers .real .real (inverseAngleOrderSample true) c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (inverseAngleOrderSample true) "x" x) rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.body := by
  constructor
  · norm_num [rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder, inverseAngleOrderSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · filter_upwards [Ioo_mem_nhds (show (1/2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h4 : 0 < 4*x := by positivity
    have hp : -1 < (4*x)⁻¹ := by
      have : 0 < (4*x)⁻¹ := by positivity
      linarith
    have hq : (4*x)⁻¹ < 1 := by
      exact (inv_lt_one₀ h4).2 (by linarith [hx.1])
    norm_num [rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder, rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction, inverseAngleOrderSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, hx0, div_eq_mul_inv, mul_comm (1/4 : ℝ), hp, hq]
    simpa only [div_eq_mul_inv, one_mul, Real.rpow_neg_one] using And.intro hp hq

theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder_instance_complex :
    (∀ c ∈ rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (inverseAngleOrderSample true) c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.varyingVariables (Function.update (inverseAngleOrderSample true) "x" x) rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder.body := by
  constructor
  · norm_num [rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder, inverseAngleOrderSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    let z := fun x : ℂ => (4*x)⁻¹
    have hz : ContinuousAt z (1 : ℂ) := by dsimp [z]; fun_prop (disch := norm_num)
    have hp : ∀ᶠ x : ℂ in 𝓝 1, (1+z x) ∈ Complex.slitPlane :=
      (continuousAt_const.add hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [z, Complex.mem_slitPlane_iff]))
    have hq : ∀ᶠ x : ℂ in 𝓝 1, (1-z x) ∈ Complex.slitPlane :=
      (continuousAt_const.sub hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [z, Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hp, hq] with x hx hp hq
    dsimp [z] at hp hq
    norm_num [rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReductionAtAnyOrder, rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction, inverseAngleOrderSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, hx, Complex.slitPlane_ne_zero hx, PrincipalDomain.complex, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ), hp, hq]
    simpa only [div_eq_mul_inv, one_mul, Complex.cpow_neg_one, sub_eq_add_neg] using And.intro hp hq

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder_instance_real :
    (∀ c ∈ rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.conditions, ConditionHoldsWithPowers .real .real (inverseAngleOrderSample false) c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (inverseAngleOrderSample false) "x" x) rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.body := by
  constructor
  · norm_num [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder, inverseAngleOrderSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · filter_upwards [Ioo_mem_nhds (show (1/2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h4 : 0 < 4*x := by positivity
    have hp : -1 < x / 4 := by
      have : 0 < x / 4 := by positivity
      linarith
    have hq : x / 4 < 1 := by
      linarith [hx.2]
    norm_num [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder, rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction, inverseAngleOrderSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, hx0, div_eq_mul_inv, mul_comm (1/4 : ℝ), hp, hq]
    simpa only [div_eq_mul_inv, one_mul, Real.rpow_neg_one] using And.intro hp hq

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder_instance_complex :
    (∀ c ∈ rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (inverseAngleOrderSample false) c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.varyingVariables (Function.update (inverseAngleOrderSample false) "x" x) rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder.body := by
  constructor
  · norm_num [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder, inverseAngleOrderSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    let z := fun x : ℂ => x/4
    have hz : ContinuousAt z (1 : ℂ) := by dsimp [z]; fun_prop (disch := norm_num)
    have hp : ∀ᶠ x : ℂ in 𝓝 1, (1+z x) ∈ Complex.slitPlane :=
      (continuousAt_const.add hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [z, Complex.mem_slitPlane_iff]))
    have hq : ∀ᶠ x : ℂ in 𝓝 1, (1-z x) ∈ Complex.slitPlane :=
      (continuousAt_const.sub hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [z, Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hp, hq] with x hx hp hq
    dsimp [z] at hp hq
    norm_num [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionAtAnyOrder, rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction, inverseAngleOrderSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, hx, Complex.slitPlane_ne_zero hx, PrincipalDomain.complex, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ), hp, hq]
    simpa only [div_eq_mul_inv, one_mul, Complex.cpow_neg_one, sub_eq_add_neg] using And.intro hp hq

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder_instance_real :
    (∀ c ∈ rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.conditions, ConditionHoldsWithPowers .real .real (inverseAngleOrderSample true) c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (inverseAngleOrderSample true) "x" x) rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.body := by
  constructor
  · norm_num [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder, inverseAngleOrderSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · filter_upwards [Ioo_mem_nhds (show (1/2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h4 : 0 < 4*x := by positivity
    have hp : -1 < (4*x)⁻¹ := by
      have : 0 < (4*x)⁻¹ := by positivity
      linarith
    have hq : (4*x)⁻¹ < 1 := by
      exact (inv_lt_one₀ h4).2 (by linarith [hx.1])
    norm_num [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder, rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction, inverseAngleOrderSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, hx0, div_eq_mul_inv, mul_comm (1/4 : ℝ), hp, hq]
    simpa only [div_eq_mul_inv, one_mul, Real.rpow_neg_one] using And.intro hp hq

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder_instance_complex :
    (∀ c ∈ rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (inverseAngleOrderSample true) c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.varyingVariables (Function.update (inverseAngleOrderSample true) "x" x) rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder.body := by
  constructor
  · norm_num [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder, inverseAngleOrderSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    let z := fun x : ℂ => (4*x)⁻¹
    have hz : ContinuousAt z (1 : ℂ) := by dsimp [z]; fun_prop (disch := norm_num)
    have hp : ∀ᶠ x : ℂ in 𝓝 1, (1+z x) ∈ Complex.slitPlane :=
      (continuousAt_const.add hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [z, Complex.mem_slitPlane_iff]))
    have hq : ∀ᶠ x : ℂ in 𝓝 1, (1-z x) ∈ Complex.slitPlane :=
      (continuousAt_const.sub hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [z, Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hp, hq] with x hx hp hq
    dsimp [z] at hp hq
    norm_num [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionAtAnyOrder, rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction, inverseAngleOrderSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, hx, Complex.slitPlane_ne_zero hx, PrincipalDomain.complex, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ), hp, hq]
    simpa only [div_eq_mul_inv, one_mul, Complex.cpow_neg_one, sub_eq_add_neg] using And.intro hp hq

end OSR.Rubi
