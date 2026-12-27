module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule019LinearPowerTimesCosTimesPowerOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReduction
public import OSR.Rubi.Chapter04.Section04_07_06.ProofsRule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section

/-! # Affine weights in trigonometric integration by parts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate with
  id := "integration.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:16"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors.conditions
      rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors.body rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors.result
      rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (c + d * t)) (n + 1) = P.pow (a + b * I.sin (c + d * t)) n *
    (a + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.sin (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors_holds_real : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors_holds_complex : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate with
  id := "integration.rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:17"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors.conditions
      rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors.body rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors.result
      rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors, rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (c + d * t)) (n + 1) = P.pow (a + b * I.cos (c + d * t)) n *
    (a + b * I.cos (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.cos (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors_holds_real : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors_holds_complex : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate with
  id := "integration.rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:18"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors.conditions
      rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors.body rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors.result
      rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors, rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.tan (c + d * t)) (n + 1) = P.pow (a + b * I.tan (c + d * t)) n *
    (a + b * I.tan (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (sn1 * cs1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors_holds_real : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors_holds_complex : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate with
  id := "integration.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:19"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors.conditions
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors.body rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors.result
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.cot (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.cot (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.cot (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.cot (c + d * t)) n * (a + b * I.fn UnaryOperation.cot (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (cs1 * sn1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors_holds_real : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors_holds_complex : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate with
  id := "integration.rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:20"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors.conditions
      rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors.body rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors.result
      rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors, rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := fc.sec_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.sec (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.sec (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.sec (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.sec (c + d * t)) n * (a + b * I.fn UnaryOperation.sec (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * cs1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors_holds_real : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors_holds_complex : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Keep the divisor of the printed integration-by-parts formula. -/
def rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:21"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors.body rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors.result
      rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors, rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := fc.csc_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (c + d * t)) n * (a + b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sn1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
