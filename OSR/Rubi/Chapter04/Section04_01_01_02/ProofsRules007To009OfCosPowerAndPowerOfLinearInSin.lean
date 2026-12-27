module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4112r8` with the condition `f ≠ 0`. -/
def rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction with
    id := rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.var "m") (.var "p")) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #8: lowering `m` by 1. -/
theorem rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
        rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result
      rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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

theorem rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReduction` where the denominators of the result are not zero. -/
def rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule := {rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReduction with
  id := rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReduction.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
        rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, Hg1, Ho1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H8 (by push_cast; ring)
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) - 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x))⁻¹)) (k1 - 1) H8
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz2 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := hz2
  have hp4 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) - 1 / 2 + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * ((a + b * I.sin
      (e + f * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 2) (r := P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) - 1 / 2 + -1 * 1) (r :=
      I.root (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * ((a + b * I.sin
      (e + f * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H2)) (H1))
      (H6)⟩, mul_ne_zero (pow_ne_zero _ (H1)) (H6)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.sin
      (e + f * x)) ^ k1 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * a ^ 2 * (k1 : 𝕜) + a ^ 2 *
      (k2 : 𝕜) + a ^ 2 - 2 * b ^ 2 * (k1 : 𝕜) + b ^ 2)) / (a * ((k2 : 𝕜) + 2) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.sin
      (e + f * x)) ^ k1 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + I.sin (e + f * x) ^ 2 * (k2 : 𝕜) + I.sin (e + f * x) ^ 2 - 2 * (k1 : 𝕜) + 1))) /
      (a * ((k2 : 𝕜) + 2) * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show (k2 : 𝕜) + 2 = 2 * ((k2 : 𝕜) / 2 + 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize I.root (a + b * X2) 2 = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k2 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm.conditions rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm.body rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm.result rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = 1 - 2 * m := by linear_combination hq2
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1) (r := P.pow (g * I.cos
      (e + f * x)) (1 - 2 * m) * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) (1 - 2 * m)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : f * g * (m + -1 * 1) ≠ 0 := by
    rw [show f * g * (m + -1 * 1) = (m - 1) * f * g by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) (H3)) (H2)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      (1 - 2 * m) * b ^ 2) / (a + b * I.sin (e + f * x)) ^ 2) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      (1 - 2 * m))) / (a + b * I.sin (e + f * x)) ^ 2) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn2 : m + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (g * X1) (1 - 2 * m) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm_holds_real : rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm.HoldsForAllExponents .real := (rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm_holds_complex : rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi04_01_01_02Rule007CosPowerTimesPowerOfLinearInSinClosedForm_holds_of_laws
    InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule008CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real
