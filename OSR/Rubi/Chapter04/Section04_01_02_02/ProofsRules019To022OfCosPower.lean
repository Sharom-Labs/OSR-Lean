module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #20: raising `m` by 1. -/
theorem rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.body
        rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.result
      rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hk1, hn2, hk2, hk3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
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
  have q1 : m * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : n * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q3 : n * (b * c + a * d) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  generalize hw1 : 2 * m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  linear_combination
    (W3 * W4 * W5 * b * (a * d * n + b * c * m + b * d * m * sn1 + b * d * n * sn1)) * hsc5 -
      W3 * W4 * W5 * (c + d * sn1) * q1 + W3 * W4 * W5 * (c - d * sn1) * q2 +
      W3 * W4 * W5 * (2 * a * sn1 + b * sn1 ^ 2 + b) * q3

theorem rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.conditions rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.body rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.result rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, Hg1, H1, -, ⟨k1, hi1⟩, ⟨k2, hi2⟩, ⟨k3, hi3⟩, H2, H3, H4, H5, H6, H7, H8, H9⟩ :=
      hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain rfl : p = (k3 : 𝕜) / 2 := by linear_combination (1 / 2) * hi3
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k3 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k3 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k3 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k3 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + -1) (r :=
      P.pow (-(a * d) / b + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * (-(a * d) / b + d * I.sin
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H10, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H12⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩,
      H1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos (e + f * x))
      ((k3 : 𝕜) / 2) * b ^ 2 * (a * (k1 : 𝕜) - a * (k2 : 𝕜) - 2 * a - b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x) * (k2 : 𝕜) + 2 * b * I.sin (e + f * x)))) / ((a - b * I.sin
      (e + f * x)) * ((k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜)) * (a + b * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos (e + f * x)) ((k3 : 𝕜) / 2) *
      (a * (k1 : 𝕜) - a * (k2 : 𝕜) - 2 * a - b * I.sin (e + f * x) * (k1 : 𝕜) - b * I.sin
      (e + f * x) * (k2 : 𝕜) + 2 * b * I.sin (e + f * x))) / ((a - b * I.sin (e + f * x)) *
      ((k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜)) * (a + b * I.sin (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜) = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 +
      (k3 : 𝕜) / 2) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k3 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X4 at *
  generalize P.pow (-(a * d) / b + d * X2) ((k2 : 𝕜) / 2) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + (k3 : 𝕜) / 2 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.conditions rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.body rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.result rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hw1 : c ≠ 0 := fun h => mul_ne_zero (mul_ne_zero H4 H7) H6 (by
      linear_combination hq2 - b * (m + p + 1) * h)
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H5) (hw1)
  obtain rfl : p = (-(a * d * m) - b * c * m - b * c) / (b * c) := (eq_div_iff (hn1)).2
      (by linear_combination hq2)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (-(a * d * m) - b * c * m - b * c) /
      (b * c) + 1) (r := P.pow (g * I.cos (e + f * x)) ((-(a * d * m) - b * c * m - b * c) /
      (b * c)) * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (-(a * d * m) - b * c * m - b * c) /
      (b * c) + 1 + -1) (r := P.pow (g * I.cos (e + f * x)) ((-(a * d * m) - b * c * m - b * c) /
      (b * c))) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : f * g * (m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1) ≠ 0 := by
    rw [show f * g * (m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1) =
        ((-1) * a * d * f * g * m) / (b * c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (H4)) (H7)) (H2)) (H1)) (H6)) (mul_ne_zero (H5) (hw1))
  refine ⟨⟨⟨hp1.1, H9⟩, hn2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      ((-(a * d * m) - b * c * m - b * c) / (b * c)) * b ^ 2 * c) / (a * (a + b * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      ((-(a * d * m) - b * c * m - b * c) / (b * c)) * c)) / (a * (a + b * I.sin
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1 ≠ 0 := by
    rw [show m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1 = ((-1) * a * d * m) / (b * c) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H7)) (H6))
        (mul_ne_zero (H5) (hw1))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (g * X1) ((-(a * d * m) - b * c * m - b * c) / (b * c)) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_real : rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.HoldsForAllExponents .real := (rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_complex : rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
