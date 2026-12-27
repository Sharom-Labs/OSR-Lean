module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Sine and cosine recurrences with the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction with
  id := "integration.rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:5"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.body
      rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.result rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have ha := left_ne_zero_of_mul hb10
  have hb := left_ne_zero_of_mul hb20
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hb1m.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hf he ha hb
  grind

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction with
  id := "integration.rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:6"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
theorem rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.body
      rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.result rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have ha := left_ne_zero_of_mul hb10
  have hb := left_ne_zero_of_mul hb20
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v)) hb1m.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v))
    hb2p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hf he ha hb
  grind

theorem rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule006CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction with
  id := "integration.rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:7"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.body
      rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.result rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have ha := left_ne_zero_of_mul hb10
  have hb := left_ne_zero_of_mul hb20
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hf he ha hb
  grind

theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule007SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction with
  id := "integration.rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:8"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.body
      rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.result rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have ha := left_ne_zero_of_mul hb10
  have hb := left_ne_zero_of_mul hb20
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v))
    hb1m.self_of_nhds (hc.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hf he ha hb
  grind

theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule008CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction with
  id := "integration.rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:9"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.body
      rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.result rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have ha := left_ne_zero_of_mul hb10
  have hb := left_ne_zero_of_mul hb20
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hf he ha hb
  grind

theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule009SinPowerTimesCosPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- Keep the written divisors; the shifted powers use bases already defined by the source. -/
def rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors : CalculusRule := { rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction with
  id := "integration.rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:10"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.conditions
      rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.body
      rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.result rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors, rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hf, he⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have ha := left_ne_zero_of_mul hb10
  have hb := left_ne_zero_of_mul hb20
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have ha2 := pow_ne_zero 2 ha
  have hb2 := pow_ne_zero 2 hb
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v))
    hb1p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hf he ha hb
  grind

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule010CosPowerTimesSinPowerReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
