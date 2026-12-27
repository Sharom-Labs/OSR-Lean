module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution.x rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution.conditions rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution.body rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution.result
      rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution.integrals rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.app2 _ (.var rfl) (.app2
    _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.int _)))) (.int _) (by decide))

theorem rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution .real :=
  rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule062XPowerOverSumOfXPowerAndSqrtBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction.conditions rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction.body rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction.result rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 2 3 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 3) (e := 2 * 3⁻¹ + -1) (r := P.pow (a + b * x ^ 3) (2
      * 3⁻¹) * (a + b * x ^ 3)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 3) (e := 1 * 3⁻¹) (r := P.pow (a + b * x ^ 3) (2
      * 3⁻¹) ^ 2 * (a + b * x ^ 3)⁻¹) 2 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨Or.inr hp2.1,
      mul_ne_zero (pow_ne_zero _ ((L.pow_ne H5))) (inv_ne_zero ((L.pow.ne_zero _ _ H5)))⟩,
      Or.inr hp2.1, mul_ne_zero (H6) (mul_ne_zero (pow_ne_zero _ ((L.pow_ne H5))) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))⟩, ⟨⟨⟨Or.inr H5, mul_ne_zero (by norm_num) (H4)⟩, pow_ne_zero _
          (H4)⟩, pow_ne_zero _ (H4)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(a * d) + b * c * x ^ 2) / (d * P.pow (a + b * x ^ 3) (2 * 3⁻¹) ^ 2
      * (c + d * x) * (a + b * x ^ 3))) (pow_fraction_pow_denominator L H5 (q := 3) (k := 2) (by push_cast; ring)) ?_
  have hx1 : P.pow (a + b * x ^ 3) (2 * 3⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : a + b * x ^ 3 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 3) (2 * 3⁻¹) = X1 at *
  generalize eD1 : a + b * x ^ 3 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction_holds_real : rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction.HoldsForAllExponents .real := rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction_holds_complex : rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule054CubicBinomialToTwoThirdsOverLinearReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.conditions rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.body rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "a" = a,
      env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H2)).2 (by linear_combination hq1)
  have hn1 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (H2) (H3)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y n := hN.mono fun y hy => by
    obtain ⟨⟨H, _, _⟩, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (-(a * e ^ 2) + c ^ 2) (b := c * d) hn1 H4 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.conditions (undefinedAtZerosOf rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.body rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.excluded) rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.result rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "a" = a,
      env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H2)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H8, H9, H10⟩, H11⟩, _, Hx⟩ := hF
  have hr0 : a + a * d / c * P.pow x n ≠ 0 := fun h => H11 (by
    have h1 := L.root_sq _ H10
    rw [h] at h1
    have h2 : a * (c + d * P.pow x n) = c * (a + a * d / c * P.pow x n) := by field_simp
    have h3 := (mul_eq_zero.1 (h2.trans (by rw [h, mul_zero]))).resolve_left H6
    rw [h, h3, pow_eq_zero_iff two_ne_zero |>.1 h1, mul_zero, add_zero])
  have hn1 : -(P.pow x n * c * d) + a
      * e ^ 2 - c ^ 2 ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : (c ^ 2 + -1 * a * e ^ 2 + c * d * P.pow x n) * I.root (a + a * d / c
      * P.pow x n) 2 ≠ 0 := by
    rw [show (c ^ 2 + -1 * a * e ^ 2 + c * d * P.pow x n) * I.root (a + a * d / c
        * P.pow x n) 2 = (-1) * I.root (a + a * d / c * P.pow x n) 2 * (-(P.pow x n * c * d) + a
        * e ^ 2 - c ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero H10 hr0))) (hn1)
  refine ⟨⟨⟨H8, Hx⟩, ⟨H8, H8, H10⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : I.root (a + a * d / c * P.pow x n) 2 ≠ 0 := (L.root_ne_zero H10 hr0)
  have hs1 : c * I.root (a + a * d / c * P.pow x n) 2 ^ 2 = a * (P.pow x n * d + c) := by
    rw [L.root_sq _ H10]; field_simp; ring
  have hn3 : P.pow x n * d + c ≠ 0 := fun h => hr0 (by
    rw [show a + a * d / c * P.pow x n = (P.pow x n * d + c)
        * (a / c) by (generalize P.pow x n = X1 at *; field_simp; ring), h, zero_mul])
  have hd1 : (P.pow x n * d + c) ≠ 0 := hn3
  generalize P.pow x n = X1 at *
  generalize I.root (a + a * d / c * X1) 2 = X2 at *
  obtain rfl : a = c * X2 ^ 2 / (X1 * d + c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H6).1
  generalize eD1 : c ^ 2 + -1 * (c * X2 ^ 2 / (X1 * d + c)) * e ^ 2 + c * d * X1 = D1 at *
  generalize eD2 : c + d * X1 + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.heads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.heads], fun E _ => ⟨rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.heads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.heads], fun E _ => ⟨rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion.heads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_off_all_cuts

end

end OSR.Rubi
