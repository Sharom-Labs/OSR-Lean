module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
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

/-- 4.1.2.2 #14: lowering `m` by 1. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.body
        rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.result
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hk1, he2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbc.self_of_nhds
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
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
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
  have q1 : n * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : n * (b * c + a * d) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  generalize hw1 : m + n + p = w1 at *
  field_simp
  subst hw1 hz2 hz3
  have q3 : (m + -1) * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  linear_combination
    (-W3 * W4 * W5 * b * (a * d * n + b * c * m - b * c + b * d * m * sn1 + b * d * n * sn1 -
      b * d * sn1)) * hsc5 - W3 * W4 * W5 * (c - d * sn1) * q1 -
      W3 * W4 * W5 * (2 * a * sn1 + b * sn1 ^ 2 + b) * q2 + W3 * W4 * W5 * (c + d * sn1) * q3

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.conditions rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.body rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.result rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, -, -, H1, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (-1) * 2 * m + 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (-1) * 2 * m + 2 * (k1 : 𝕜) + 1 + 1) (r :=
      P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) * (g * I.cos
      (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (-1) * 2 * m + 2 * (k1 : 𝕜) + 1 + 1 + -1)
      (r := P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1)) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H10, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H12⟩, mul_ne_zero (mul_ne_zero (H3) (H2))
      (H1)⟩, mul_ne_zero (H9) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) * b ^ 2 *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x))) / ((m - n - (k1 : 𝕜) - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x)))) / ((m - n - (k1 : 𝕜) - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  rw [show m - n - (k1 : 𝕜) - 1 = (-1 / 2) * (2 * n + ((-1) * 2 * m + 2 *
      (k1 : 𝕜) + 1) + 1) by ring]
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize P.pow (g * X1) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : 2 * n + ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) + 1 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.conditions rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.body rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.result rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, hq3, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain rfl : p = 1 - 2 * m := by linear_combination hq3
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1) (r := P.pow (g * I.cos
      (e + f * x)) (1 - 2 * m) * (g * I.cos (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) (1 - 2 * m)) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H13⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) (1 - 2 * m) * b ^ 2 *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x))) / ((m - n - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) (1 - 2 * m) *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x)))) / ((m - n - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  rw [show m - n - 1 = m + -1 * n + -1 * 1 by ring]
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize P.pow (g * X1) (1 - 2 * m) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : m + -1 * n + -1 * 1 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_real : rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.HoldsForAllExponents .real := (rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_complex : rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
