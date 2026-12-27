module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules007To009OfCosPowerAndPowerOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules010To013WithPowersOfCosAndLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules014To016OfCosPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.var "m") (.var "p")) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result
      rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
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
  generalize hw1 : m + p = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (TrigAndExpLaws.real)

theorem rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (TrigAndExpLaws.complex)

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.var "m") (.var "p")) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result
      rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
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
  generalize hw1 : m + p = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (TrigAndExpLaws.real)

theorem rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule012CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (TrigAndExpLaws.complex)

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.var "m") (.var "p")) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result
      rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + (-1)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + (-2)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-1)) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-2)) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : m + p = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (TrigAndExpLaws.real)

theorem rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (TrigAndExpLaws.complex)

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result
      rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬g = 0 := by grind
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
  grind

theorem rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (TrigAndExpLaws.real)

theorem rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (TrigAndExpLaws.complex)

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.var "p") (.int (-1))) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors.result
      rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionNondegenerate, rubi04_01_01_02Rule016CosPowerOverLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hpm, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬p + -1 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.cos (e + f * t)) (p + (-1)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + (-2)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (g * I.cos (e + f * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-2)) = W2 at *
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
  generalize hw1 : p + -1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (TrigAndExpLaws.real)

theorem rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (TrigAndExpLaws.complex)

end OSR.Rubi
