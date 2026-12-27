module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.7 #1: closed form. -/
theorem rubi04_07_07Rule001ExpTimesSinClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_07Rule001ExpTimesSinClosedForm.conditions
      rubi04_07_07Rule001ExpTimesSinClosedForm.body rubi04_07_07Rule001ExpTimesSinClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_07_07Rule001ExpTimesSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg)).congr_deriv ?_
  clear hba
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule001ExpTimesSinClosedForm_holds_real : rubi04_07_07Rule001ExpTimesSinClosedForm.HoldsForAllExponents .real :=
  rubi04_07_07Rule001ExpTimesSinClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_07_07Rule001ExpTimesSinClosedForm_holds_complex : rubi04_07_07Rule001ExpTimesSinClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule001ExpTimesSinClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.7 #2: closed form. -/
theorem rubi04_07_07Rule002ExpTimesCosClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_07Rule002ExpTimesCosClosedForm.conditions
      rubi04_07_07Rule002ExpTimesCosClosedForm.body rubi04_07_07Rule002ExpTimesCosClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_07_07Rule002ExpTimesCosClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _)).congr_deriv ?_
  clear hba
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule002ExpTimesCosClosedForm_holds_real : rubi04_07_07Rule002ExpTimesCosClosedForm.HoldsForAllExponents .real :=
  rubi04_07_07Rule002ExpTimesCosClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_07_07Rule002ExpTimesCosClosedForm_holds_complex : rubi04_07_07Rule002ExpTimesCosClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule002ExpTimesCosClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- 4.7.7 #3: lowering `n` by 2. -/
theorem rubi04_07_07Rule003ExpTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule003ExpTimesSinPowerReduction.conditions
      rubi04_07_07Rule003ExpTimesSinPowerReduction.body rubi04_07_07Rule003ExpTimesSinPowerReduction.result
      rubi04_07_07Rule003ExpTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule003ExpTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (d + e * v)) hbb.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d + e * t)) (n + (-1)) = P.pow (I.sin (d + e * t)) n /
    (I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (I.sin (d + e * t)) (n + (-2)) = P.pow (I.sin (d + e * t)) n /
    (I.sin (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.sin (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.sin (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule003ExpTimesSinPowerReduction_holds_real : rubi04_07_07Rule003ExpTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_07Rule003ExpTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_07Rule003ExpTimesSinPowerReduction_holds_complex : rubi04_07_07Rule003ExpTimesSinPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule003ExpTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.7 #4: lowering `m` by 2. -/
theorem rubi04_07_07Rule004ExpTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule004ExpTimesCosPowerReduction.conditions
      rubi04_07_07Rule004ExpTimesCosPowerReduction.body rubi04_07_07Rule004ExpTimesCosPowerReduction.result
      rubi04_07_07Rule004ExpTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule004ExpTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (d + e * v)) hbb.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.cos (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d + e * t)) (m + (-1)) = P.pow (I.cos (d + e * t)) m /
    (I.cos (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (I.cos (d + e * t)) (m + (-2)) = P.pow (I.cos (d + e * t)) m /
    (I.cos (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (d + e * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.cos (d + e * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.cos (d + e * t)) m = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * m ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule004ExpTimesCosPowerReduction_holds_real : rubi04_07_07Rule004ExpTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_07Rule004ExpTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_07Rule004ExpTimesCosPowerReduction_holds_complex : rubi04_07_07Rule004ExpTimesCosPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule004ExpTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
