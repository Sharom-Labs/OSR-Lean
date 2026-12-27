module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.2 #27 fails over `ℝ` at `a = 1`, `b = -1`, `x = 0`: the integrand `x² / (1 - x⁴)^(5/4)`
is defined near `0`, and the integrand `(x² (1 - x⁴)^(1/4))⁻¹` of its integral is not defined
  at `0`. -/
theorem rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction_not_holds_real : ¬rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction.HoldsForAllExponents .real := by
  intro h
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction.conditions rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction.body
      rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction.result rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction.integrals at h
  have h' := h (fun s => if s = "a" then 1 else if s = "b" then -1 else 0) ?_ 0 ?_
  · simp [rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at h'
    simp only [PowerDerivativeLaws.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_rpow_four] at h'
    have h0 := h'.1.2.self_of_nhds
    norm_num at h0
  · simp [rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    simp only [PowerDerivativeLaws.real.pow_neg_one]
    show -(1 : ℝ)⁻¹ < 0
    norm_num
  · simp [rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction, DefinedWithPowers, evalWithPowers]
    simp only [PowerDerivativeLaws.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_rpow_four]
    exact ⟨Section01_01_03_02.eventually_one_sub_pow_four_pos_near_zero.mono fun x hx => Or.inr (Or.inl hx),
      Section01_01_03_02.eventually_one_sub_pow_four_pos_near_zero.mono fun x hx => Or.inl (Real.rpow_pos_of_pos hx _).ne'⟩

end

section
open OSR OSR.Calculus

/-- `rubi1132r15` with the condition `a ≠ 0`. -/
def rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction with
    id := rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #15: raising `p` by 1. -/
theorem rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate.conditions
      rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate.body
        rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate.result
      rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate, rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hn2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_real : rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨H1, k1, hi1⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : m = (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 := by linear_combination (norm := (field_simp; ring)) (2 * n) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H11)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c * x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1) (r := P.pow (c * x) ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) * (c
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1 + -1) (r := P.pow (c * x) ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p
      * (a2 + b2 * P.pow x n)) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x n) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  have hn2 : 2 * (-(a2 * b1) / b2) * a2 * c * n * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * c * n * (p + 1) = ((-2) * b1 * c * n * (p + 1)
        * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (H7)) (H4)) (H8)) (hn1)) (pow_ne_zero _ H10)) (H11)
  have hn3 : 2 * (-(a2 * b1) / b2) * a2 * n * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * n * (p + 1) = ((-2) * b1 * n * (p + 1)
        * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H8))
        (hn1)) (pow_ne_zero _ H10)) (H11)
  refine ⟨⟨⟨H12, H13, hp4.1⟩, H13, hp5.1⟩, ⟨⟨⟨⟨hp1.1, H13, hp4.1⟩, H13, hp5.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (c * x) ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction_holds_real : rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction_holds_complex : rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction.conditions rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction.body rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction.result rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, Hg1, H1, H2, H3⟩ := hc
  obtain rfl : m = 4 * (k1 : 𝕜) + 2 := by linear_combination 4 * hi1
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hz1 : x ^ (4 * k1 + 2) = (x ^ k1) ^ 4
      * x ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 2 (by ring)
          (by simp only [zpow_ofNat])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2) (r := (x ^ k1) ^ 4 * x ^ 2) (4
      * k1 + 2) (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 3) (r := (x ^ k1) ^ 4 * x⁻¹) (4
      * k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹)
      * (a + b * x ^ 4)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 3 + -1) (r := (x ^ k1) ^ 4
      * (x ^ 2)⁻¹) (4 * k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 4) (5
      * 4⁻¹) * ((a + b * x ^ 4) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 4) (r := (x ^ k1) ^ 4
      * (x ^ 2)⁻¹) (4 * k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : 2 * (k1 : 𝕜) - 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 - 1 ≠ 0)
  have hx1 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : b * (4 * (k1 : 𝕜) + 2 + -1 * 4) * (P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b
      * x ^ 4)⁻¹) ≠ 0 := by
    rw [show b * (4 * (k1 : 𝕜) + 2 + -1 * 4) * (P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b
        * x ^ 4)⁻¹) = (2 * P.pow (a + b * x ^ 4) (5 * 4⁻¹) * b * (2 * (k1 : 𝕜) - 1)) / ((a + b
        * x ^ 4)) by (generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H3)) (hn1))
        ((L.pow.ne_zero _ _ H5))
  have hn3 : b * (4 * (k1 : 𝕜) + 2 + -1 * 4) ≠ 0 := by
    rw [show b * (4 * (k1 : 𝕜) + 2 + -1 * 4) = 2 * b * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp6.1, Or.inr H5, H6⟩, ⟨⟨hp2.1, Or.inr hp3.1, hn2⟩, hn3⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : 4 * (k1 : 𝕜) + 2 + -1 * 4 ≠ 0 := by
    rw [show 4 * (k1 : 𝕜) + 2 + -1 * 4 = 2 * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  have hx3 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : 4 * (k1 : 𝕜) + 2 + -1 * 4 = D1 at *
  generalize eD2 : a + b * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_real : rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_complex : rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction_holds_complex : rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction, rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction_holds_real : rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction, rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
