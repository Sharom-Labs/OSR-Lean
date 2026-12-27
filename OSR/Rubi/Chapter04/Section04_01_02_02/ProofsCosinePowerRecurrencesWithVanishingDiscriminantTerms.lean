module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Cosine recurrences with a linear weight in sine and no order selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence without order and integrality selection tests. -/
def rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.var "c") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hn2 := (mul_ne_zero_iff.mp hb10).1
  have hg1 : g ^ 2 ≠ 0 := pow_ne_zero 2 hn2
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : p + 1 = w1 at *
  rcases he1 with rfl | he1
  · field_simp
    subst hw1 hz1 hz2
    grind
  · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.mp (add_neg_eq_zero.mp he1)
    · field_simp
      subst hw1 hz1 hz2
      clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
      grind
    · field_simp
      subst hw1 hz1 hz2
      clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
      grind

theorem rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written recurrence without order and integrality selection tests. -/
def rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.var "d") (.app2 .mul (.var "m") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
        rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result
      rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hg2, hn2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 := (mul_ne_zero_iff.mp hba0).1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  rcases he1 with h | h
  · grind
  · rcases h with rfl | he1 <;> grind

theorem rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- The written recurrence without order and integrality selection tests. -/
def rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.app2 .mul (.var "m") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
        rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result
      rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hg1, hg3, hn2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg2 := (mul_ne_zero_iff.mp hba0).1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : 2 * m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  rcases he1 with h | h
  · grind
  · rcases h with rfl | he1 <;> grind

theorem rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
