module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4512r32` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction with
    id := rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #32: lowering `n` by 2. -/
theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-2)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4512r33` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction with
    id := rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "n")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #33: rewriting as another integral. -/
theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4512r34` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction with
    id := rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #34: lowering `n` by 1. -/
theorem rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬a = 0 ∧ ¬f = 0) ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (a * f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-1)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real
