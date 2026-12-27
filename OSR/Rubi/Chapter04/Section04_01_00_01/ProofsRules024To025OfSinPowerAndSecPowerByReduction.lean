module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4101r18` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #18: raising `n` by 2. -/
theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.sec (e + f * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4101r19` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #19: lowering `m` by 2. -/
theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + (-1)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-1)) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real
