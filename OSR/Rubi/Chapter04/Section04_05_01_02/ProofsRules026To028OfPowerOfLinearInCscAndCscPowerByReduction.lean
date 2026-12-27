module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
public import OSR.Toolkit.IntegerExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4512r27` with the conditions `f ≠ 0` and `n ≠ 0`. -/
def rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .or (.gt (.int (-1)) (.var "n")) (.eq (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0), .ne
      (.var "n") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #27: lowering `m` by 2 and raising `n` by 1. -/
theorem rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, -, -, hi1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + 1) = P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n
    * (d * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  field_simp
  subst hz2
  grind

theorem rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4512r28` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #28: lowering `m` by 2. -/
theorem rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1, hi1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #26: raising `n` by 1. -/
theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions
      rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.body
      rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb40 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * (a ^ 2 + -b ^ 2) = 0 := by
    try simp only [mul_eq_zero]
    tauto
  have q2 : m + n + 1 = 0 := by
    try simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  grind

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_off_all_cuts : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- `rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction` with the condition that it needs where a power with an integer exponent has its usual
value at base 0. -/
def rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions ++ [.ne (.var "d") (.int 0)] }

/-- 4.5.1.2 #26 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions ++ [.ne (.var "d") (.int 0)]) rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.result
      rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction] at hc h0
  clear hF h
  generalize env "a" = a, env "b" = b, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.Holds .real :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_real

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex_integer_exponents : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.Holds .complex :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_off_all_cuts

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction) rfl [] (by simp [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_real.off_all_cuts_real

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction) rfl [] (by simp [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_off_all_cuts

end

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real.off_all_cuts_real
