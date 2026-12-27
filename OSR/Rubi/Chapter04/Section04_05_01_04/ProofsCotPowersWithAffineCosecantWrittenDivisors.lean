module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.ProofsRule003CotPowerTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_01_04.ProofsRules004To007WithPowersOfCotAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_04.ProofsRules012To014WithPowersOfCotAndLinearInCscByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Cotangent powers with affine cosecant factors, without recurrence-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #3: keep the conditions used by the formula. -/
def rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate with
  id := "integration.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.conditions
      rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.body
      rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.result rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors, rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb3.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb3.self_of_nhds
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.fn UnaryOperation.cot (c + d * v)) hb2m.self_of_nhds
    (hco.const_mul _)).const_mul _).mul (((hcs').const_mul _).const_add _)).mul_const _).neg).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m = V
  have hsc := cscr (c + d * t) hb3.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : e * kn = z2 at *
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_real : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_complex : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #4: keep the conditions used by the formula. -/
def rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors.body
        rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors.result
      rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate, rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hg2⟩ := hcs
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hg1 := left_ne_zero_of_mul hbb0
  have hg3 := pow_ne_zero 2 hg1
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.fn UnaryOperation.cot (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _)).mul_const
    _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + 1) = P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m
    * (e * I.fn UnaryOperation.cot (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + 2) = P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m
    * (e * I.fn UnaryOperation.cot (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 2) = W2 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #13: keep the conditions used by the formula. -/
def rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors : CalculusRule := { rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate with
  id := "integration.rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors.conditions
      rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors.body
        rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors.result
      rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors, rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate, rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hn2 : b ≠ 0 := hcs
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + (-2)) = P.pow (e * I.fn UnaryOperation.cot (c + d * t))
    m / (e * I.fn UnaryOperation.cot (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + (-2)) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_real : rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors.HoldsForAllExponents
  .real :=
  rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_complex : rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #15: keep the conditions used by the formula. -/
def rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors : CalculusRule := { rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion with
  id := "integration.rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors.conditions
      rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors.body rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors.result
      rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors, rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hn1 : a ^ 2 + -b ^ 2 ≠ 0 := hcs
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hg2 := left_ne_zero_of_mul hbb0
  have hg1 := pow_ne_zero 2 hg2
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + 2) = P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m
    * (e * I.fn UnaryOperation.cot (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 2) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_real : rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_complex : rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
