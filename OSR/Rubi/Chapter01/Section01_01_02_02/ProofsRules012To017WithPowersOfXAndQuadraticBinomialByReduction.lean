module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules011To017ByReduction
import OSR.Toolkit.ConditionWeakening

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.body rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.result rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction, rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients]))
    (rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws L O)

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.body rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.result rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨-, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (1
      * 4⁻¹) * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 5 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (1 * 4⁻¹)
      * (a + b * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  refine ⟨⟨H4, Or.inr hp2.1, mul_ne_zero (H6) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H4, Or.inr H5, H6⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.body rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.result rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨-, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹ * (a + b * x ^ 2)) (-1) 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹ + -1) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one,
          one_mul])
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := c * x) (e := 3 * 2⁻¹) (r := I.root (c * x) 2 * (c
      * x)) 1 (L.root_pow _ _ H4 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn4 : I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) ≠ 0 := by
    rw [show I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) = P.pow (a + b
        * x ^ 2) (1 * 4⁻¹) * c * x * I.root (c * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H1)) (hn2)) ((L.root_ne_zero H4 hn3))
  have hn5 : b * I.root (c * x) 2 ≠ 0 := by
    rw [show b * I.root (c * x) 2 = b * I.root (c * x) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero H4 hn3))
  refine ⟨⟨⟨Or.inr hp3.1, Or.inr H5⟩, hn4⟩, ⟨⟨⟨Or.inr hp1.1, H4, hn5⟩,
      mul_ne_zero (by norm_num) (H3)⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c * x) 2 ≠ 0 := (L.root_ne_zero H4 hn3)
  have hs1 := L.root_sq _ H4
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : c = X2 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  field_simp
  field_simp
  ring

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
