module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #4: lowering `n` by 2. -/
theorem rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.conditions
      rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.body
        rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.result
      rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hk1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.tan (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + (-1)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + (-2)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4102r6` with the condition `f ≠ 0`. -/
def rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction with
    id := rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #6: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.body
        rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.result
      rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate, rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + 1) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (b * I.tan (e + f * t)) (n + 2) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.conditions rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.body rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.result rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (b * I.tan
      (e + f * x)) 2 * (b * I.tan (e + f * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination b * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : a * I.sin (e + f * x) ≠ 0 := by
    rw [show a * I.sin (e + f * x) = a * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H1) (hn2)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a * I.sin
      (e + f * x)) 2 * (a * I.sin (e + f * x))) 1 (L.root_pow _ _ H4 hn3)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H7 ⊢
  have hn4 : I.root (a * I.sin (e + f * x)) 2 * (a * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a * I.sin (e + f * x)) 2 * (a * I.sin (e + f * x)) = a * I.sin
        (e + f * x) * I.root (a * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (hn2)) ((L.root_ne_zero H4 hn3))
  have hn5 : b * f * I.root (b * I.tan (e + f * x)) 2 ≠ 0 := by
    rw [show b * f * I.root (b * I.tan (e + f * x)) 2 = b * f * I.root (b * I.tan
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨H5, hr1⟩, Or.inr hp2.1, hn4⟩, ⟨⟨⟨H4, ⟨H5, hr1⟩, hn5⟩, pow_ne_zero _ (H3)⟩,
      fun _ => hn3, fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((a * I.cos (e + f * x) * I.root (b * I.tan (e + f * x)) 2 ^ 2 + b * I.cos
      (e + f * x) ^ 2 * I.root (a * I.sin (e + f * x)) 2 ^ 2 - b * I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 ^ 2 - b * I.sin
      (e + f * x) ^ 2 * I.root (a * I.sin (e + f * x)) 2 ^ 2) / (I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 * I.root (b * I.tan
      (e + f * x)) 2 * b ^ 2)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-I.root (a * I.sin (e + f * x)) 2) / (b * I.tan (e + f * x) * I.root
      (b * I.tan (e + f * x)) 2 * I.cos (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((a) / (I.cos (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin
      (e + f * x)) 2 * I.root (b * I.tan (e + f * x)) 2 * b ^ 2)) hs1 ?_
  have hs2 := L.root_sq _ H4
  refine eq_of_eq_add_mul_sub ((-1) / (b * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 * I.root
      (b * I.tan (e + f * x)) 2 * I.cos (e + f * x) ^ 2)) hs2 ?_
  refine eq_of_eq_add_mul_sub ((a) / (b * I.cos (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin
      (e + f * x)) 2 * I.root (b * I.tan (e + f * x)) 2)) (L.fn.tan_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H5)
  have hx2 : I.root (a * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H4 hn3)
  have hx3 : I.root (b * I.tan (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize I.root (b * X2) 2 = X3 at *
  generalize I.root (a * X1) 2 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_real : rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.HoldsForAllExponents .real := rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_complex : rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_real.off_all_cuts_real
