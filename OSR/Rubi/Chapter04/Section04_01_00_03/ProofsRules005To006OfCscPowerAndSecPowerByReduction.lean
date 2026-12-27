module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4103r5` with the condition `f ≠ 0`. -/
def rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction with
    id := rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #5: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬m + -1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow (a * I.fn UnaryOperation.csc (e + f * t))
    m / (a * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow (a * I.fn UnaryOperation.csc (e + f * t))
    m / (a * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq, fc.csc_eq] at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + (-2)) = W2 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W4 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) m = W5 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_a : a ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbd_b : b ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4103r6` with the condition `f ≠ 0`. -/
def rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction with
    id := rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #6: raising `m` by 2 and lowering `n` by 2. -/
theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m
    * (a * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + 2) = P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m
    * (a * I.fn UnaryOperation.csc (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq, fc.csc_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + 1) = W3 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + 2) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_a : a ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbd_b : b ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real
