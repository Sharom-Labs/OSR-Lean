module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Sine and secant recurrences with the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:15"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

omit [CharZero 𝕜] in
theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.body
        rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.result
      rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have ha := left_ne_zero_of_mul hba0
  have hb := left_ne_zero_of_mul hbc0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + (-1)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-1)) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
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
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule022SinPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:16"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.app1 .neg (.var "n"))) (.int 0)] }

theorem rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.body
        rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.result
      rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule022SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have ha := left_ne_zero_of_mul hba0
  have hb := left_ne_zero_of_mul hbc0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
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

theorem rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:17"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
theorem rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.body
        rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.result
      rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule023SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have ha := left_ne_zero_of_mul hba0
  have hb := left_ne_zero_of_mul hbc0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.sec (e + f * v))
    hd4.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0)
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
  have hp4 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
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
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:18"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.app1 .neg (.var "n"))) (.int 0)] }

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.body
        rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.result
      rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule024SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have ha := left_ne_zero_of_mul hba0
  have hb := left_ne_zero_of_mul hbc0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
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

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:19"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.app1 .neg (.var "n"))) (.int 0)] }

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.body
        rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.result
      rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule025SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have ha := left_ne_zero_of_mul hba0
  have hb := left_ne_zero_of_mul hbc0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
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

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:20"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.body
        rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.result
      rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have ha := left_ne_zero_of_mul hba0
  have hb := left_ne_zero_of_mul hbc0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W3 at *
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
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
