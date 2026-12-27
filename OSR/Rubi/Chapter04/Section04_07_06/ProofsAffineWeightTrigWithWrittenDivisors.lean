module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule001LinearPowerTimesSinPowerTimesCosReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule002LinearPowerTimesSinTimesCosPowerReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule007LinearPowerTimesCscPowerTimesCotReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule008LinearPowerTimesSecSquaredTimesTanPowerReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule009LinearPowerTimesCscSquaredTimesCotPowerReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRules004To006OfLinearPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section

/-! # Affine weights in trigonometric integration by parts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate with
  id := "integration.rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:1"
  conditions := [.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors.conditions
      rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors.body rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors.result
      rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors, rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * t)) (n + 1) = P.pow (I.sin (a + b * t)) n * (I.sin (a + b * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.sin (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors_holds_real : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors_holds_complex : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate with
  id := "integration.rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:2"
  conditions := [.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors.conditions
      rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors.body rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors.result
      rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors, rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * t)) (n + 1) = P.pow (I.cos (a + b * t)) n * (I.cos (a + b * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.cos (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors_holds_real : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors_holds_complex : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate with
  id := "integration.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:6"
  conditions := [.eq (.var "p") (.int 1),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)] }

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors.conditions
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors.body rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors.result
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors, rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors_holds_real : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors_holds_complex : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate with
  id := "integration.rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:7"
  conditions := [.eq (.var "p") (.int 1),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)] }

theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors.conditions
      rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors.body rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors.result
      rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors, rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csc (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors_holds_real : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors_holds_complex : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate with
  id := "integration.rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:8"
  conditions := [.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors.conditions
      rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors.body rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors.result
      rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors, rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.tan (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (n + 1) = P.pow (I.tan (a + b * t)) n * (I.tan (a + b * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors_holds_real : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors_holds_complex : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate with
  id := "integration.rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:9"
  conditions := [.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors.conditions
      rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors.body rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors.result
      rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors, rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cot (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.cot (a + b * t)) n *
    (I.fn UnaryOperation.cot (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors_holds_real : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors_holds_complex : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
