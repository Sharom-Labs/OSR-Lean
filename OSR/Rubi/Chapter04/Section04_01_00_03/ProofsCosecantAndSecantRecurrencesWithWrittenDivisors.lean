module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Cosecant and secant recurrences with written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the written divisors; the original powers provide nonzero bases. -/
def rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:5"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int (-1))) (.int 0)] }

omit [CharZero 𝕜] in

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors.body
        rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors.result
      rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors, rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have ha := left_ne_zero_of_mul hbb0
  have hb := left_ne_zero_of_mul hbd0
  have ha2 := pow_ne_zero 2 ha
  have hb2sq := pow_ne_zero 2 hb
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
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

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the written divisors; the original powers provide nonzero bases. -/
def rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:6"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

omit [CharZero 𝕜] in

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors.body
        rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors.result
      rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors, rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have ha := left_ne_zero_of_mul hbb0
  have hb := left_ne_zero_of_mul hbd0
  have ha2 := pow_ne_zero 2 ha
  have hb2sq := pow_ne_zero 2 hb
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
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

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the written divisors; the original powers provide nonzero bases. -/
def rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:8"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors.body
      rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors.result rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors, rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have ha := left_ne_zero_of_mul hb20
  have hb := left_ne_zero_of_mul hb40
  have ha2 := pow_ne_zero 2 ha
  have hb2sq := pow_ne_zero 2 hb
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  clear hf he
  grind

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- Keep the written divisors; the original powers provide nonzero bases. -/
def rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:9"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors.body
      rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors.result rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors, rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have ha := left_ne_zero_of_mul hb20
  have hb := left_ne_zero_of_mul hb40
  have ha2 := pow_ne_zero 2 ha
  have hb2sq := pow_ne_zero 2 hb
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hf he
  grind

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- Keep the written divisors; the original powers provide nonzero bases. -/
def rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction with
  id := "integration.rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:10"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors.body
      rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors.result rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors, rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have ha := left_ne_zero_of_mul hb20
  have hb := left_ne_zero_of_mul hb40
  have ha2 := pow_ne_zero 2 ha
  have hb2sq := pow_ne_zero 2 hb
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4p.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hf he
  grind

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end OSR.Rubi
