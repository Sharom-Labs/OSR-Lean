module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1122r8` with the condition `a ≠ 0`. -/
def rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #8: raising `p` by 1. -/
theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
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

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.body rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.result rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * (c * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (5 * 4⁻¹)
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (5
      * 4⁻¹) * ((a + b * x ^ 2) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : (k1 : 𝕜) - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
      * x ^ 2)⁻¹) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
        * x ^ 2)⁻¹) = (((k1 : 𝕜) - 3) * P.pow (a + b * x ^ 2) (5 * 4⁻¹) * b) / ((a + b
        * x ^ 2)) by (generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H4)) ((L.pow.ne_zero _ _ H6))
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) = ((k1 : 𝕜) - 3) * b by (field_simp; ring)]
    exact mul_ne_zero (hn1) (H4)
  refine ⟨⟨hp5.1, Or.inr H6, H7⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn2⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination c * h)
  have hn5 : 2 * ((k1 : 𝕜) / 2) + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 3 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real
