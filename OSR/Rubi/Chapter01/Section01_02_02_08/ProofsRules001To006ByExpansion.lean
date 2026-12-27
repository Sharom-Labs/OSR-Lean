module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_08.StatedRules001To017
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Product rule for the explicit term, with the polynomial residual supplied by each rule. -/
theorem Section01_02_02_08.hasDerivAt_linear_power_div_sqrt_reduction {d e T K t p : ℝ} {Q Φ : ℝ → ℝ} {k : ℤ} {q' : ℝ}
    (dq : HasDerivAt Q q' t) (pq : 0 < Q t)
    (dl : d+e*t≠0) (nz : ((k:ℝ)+1)*T≠0)
    (identity : ((k:ℝ)+1)*T=e^3*(((k:ℝ)+1)*e*Q t+(d+e*t)*q'/2)+K*(d+e*t)*p)
    (res : HasDerivAt Φ ((d+e*t)^(k+1)*(√(Q t))⁻¹*p) t) :
    HasDerivAt (fun x => e^3*(d+e*x)^(k+1)*√(Q x)*(((k:ℝ)+1)*T)⁻¹ + K*(((k:ℝ)+1)*T)⁻¹*Φ x)
      ((d+e*t)^k*(√(Q t))⁻¹) t := by
  let L := d+e*t
  let S := √(Q t)
  let V := ((k:ℝ)+1)*T
  have sp : S≠0 := (Real.sqrt_pos.mpr pq).ne'
  have ss : S^2 = Q t := Real.sq_sqrt pq.le
  have nzl : L ≠ 0 := dl
  have zz : V ≠ 0 := nz
  have dp := (hasDerivAt_zpow (k+1) L (Or.inl nzl)).comp t (Toolkit.hasDerivAt_real_linear d e t)
  have ds := dq.sqrt pq.ne'
  have dh := (((dp.const_mul (e^3)).mul ds).mul_const V⁻¹).add (res.const_mul (K*V⁻¹))
  apply dh.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one]
  change ((e^3*((↑k+1)*L^k*e)*S+e^3*L^(k+1)*(q'/(2*S)))*V⁻¹ +
    K*V⁻¹*(L^(k+1)*S⁻¹*p)) = L^k*S⁻¹
  rw [zpow_add_one₀ nzl]
  change V = e^3*(((k:ℝ)+1)*e*Q t+L*q'/2)+K*L*p at identity
  rw [← ss] at identity
  generalize he : L^k = H
  field_simp [sp,zz]
  linear_combination -2*H*identity

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H2 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.conditions (undefinedAtZerosOf rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.excluded) rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H7 (by linear_combination (d + e * x) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H6 hn1
  have hn3 : -a - b * x ^ 2 - c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h + 1 * L.root_sq _ H6)
  have hn5 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn6 : d + e * x ≠ 0 := fun h => H7 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn7 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = (-1)
        * I.root (a + b * x ^ 2 + c * x ^ 4) 2 * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)) (hn6)
  refine ⟨⟨⟨H6, hn7⟩, H6, hn7⟩, ?_⟩
  have hn8 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn9 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule001OneOverProductOfLinearAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.body rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H2 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.conditions (undefinedAtZerosOf rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.body rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.excluded) rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.result rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H5, H6⟩, Hx⟩ := hF
  have hr1 : a + c * x ^ 4 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := c) 3 (f := fun y => a + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d + e * x ≠ 0 := fun h => H6 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn3 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + c * x ^ 4) 2 = (-1) * I.root (a + c
        * x ^ 4) 2 * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero H5 hr1))) (hn1)) (hn2)
  refine ⟨⟨⟨H5, hn3⟩, H5, hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hn4 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule002OneOverProductOfLinearAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.conditions rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H6 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.conditions (undefinedAtZerosOf rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.excluded) rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.result rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.conditions rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H5 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.conditions (undefinedAtZerosOf rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.body rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.excluded) rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.result rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H7)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize eD1 : a + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

end

end OSR.Rubi
