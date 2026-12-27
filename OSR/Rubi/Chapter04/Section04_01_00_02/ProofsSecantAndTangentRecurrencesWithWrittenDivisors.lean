module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Tangent power recurrences with the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the written divisors; shifted powers use the bases from the source. -/
def rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction with
  id := "integration.rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:20"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors.body
      rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors.result rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hf he ha hb ha2 hb2sq
  grind

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- Keep the written divisors; shifted powers use the bases from the source. -/
def rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction with
  id := "integration.rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:21"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors.body
      rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors.result rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hf he ha hb ha2 hb2sq
  grind

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- Keep the written divisors; shifted powers use the bases from the source. -/
def rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction with
  id := "integration.rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:22"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors.body
      rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors.result rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hf he ha hb ha2 hb2sq
  grind

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- Keep the written divisors; shifted powers use the bases from the source. -/
def rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction with
  id := "integration.rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:23"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (-1))) (.int 0)] }

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors.body
      rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors.result rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hf he ha hb ha2 hb2sq
  grind

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- Keep the written divisors; shifted powers use the bases from the source. -/
def rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction with
  id := "integration.rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:24"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors.body
      rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors.result rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hf he ha hb ha2 hb2sq
  grind

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- Keep the written divisors; shifted powers use the bases from the source. -/
def rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction with
  id := "integration.rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:25"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (-1))) (.int 0)] }

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors.conditions
      rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors.body
      rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors.result rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hf he ha hb ha2 hb2sq
  grind

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_real : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_complex : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end OSR.Rubi
