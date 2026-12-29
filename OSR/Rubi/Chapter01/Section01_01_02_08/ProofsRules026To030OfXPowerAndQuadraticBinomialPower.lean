module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules023To038WithPowersOfLinear
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SignCalc
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsAtExponentMinusOne -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #97: splitting into two integrals. -/
theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions
      rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result
      rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  field_simp

theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r29` with the conditions `a ≠ 0` and `b ≠ 0`. -/
def rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #29: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1128r98` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #98: raising `m` by 1. -/
theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : SignSymmetryLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, Ho3, ⟨k3, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k3 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hk1 : 1 < k1 := (S.lt_int 1 k1).1 (by simpa using Ho1)
  have hk2 : -2 < k2 := (S.lt_int (-2) k2).1 (by simpa using Ho2)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k1 + k2 - 1 by omega)
  have hj : (k1 : 𝕜) + k2 - 1 = j := by exact_mod_cast congrArg (Int.cast (R := 𝕜)) hj
  have H7 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * ((k3 : 𝕜) / 2) + 1 ≠ 0 := fun h =>
    O.combination _ _ _ _ 1 1 j (by decide) Ho3 Ho3 (by push_cast; linear_combination h - hj)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz1 : x ^ (k1 + k2 - 1) = x ^ k1 * x ^ k2
      * x⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := x ^ k1 * x ^ k2
      * x⁻¹) (k1 + k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := (k3 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x ^ 2) ((k3 : 𝕜) / 2) * (a + b * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 + k2 - 2) = x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹) (k1 + k2 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hp7 := L.shift (v := a + b * x ^ 2) (e := (k3 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x ^ 2) ((k3 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨hp2.1, hp3.1, hp8.1⟩, hp3.1, hp9.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, hp5.1⟩,
      mul_ne_zero (H5) (H7)⟩, mul_ne_zero (H5) (H7)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) ((k3 : 𝕜) / 2) = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize x ^ k1 = X5 at *
  generalize eD1 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * ((k3 : 𝕜) / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real
    (.real .none)

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
