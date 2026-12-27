module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.SubstitutionRule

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

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

/-- RUBI 1.4.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 12 (OSR legacy ID). -/
def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm : CalculusRule := { rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03 with
  id := "integration.rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:12"
  priority := 102580
  description := "RUBI 1.4.3, source rule 12 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:12"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#12" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluated_holds_real : rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluated_holds_complex : rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.body rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.result rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "w0" = w0, env "w1" = w1, env "w2" = w2, env "m" = m, env "u0" = u0,
      env "u1" = u1, env "f" = f, env "j" = j, env "k" = k, env "v0" = v0, env "v1" = v1,
      env "v2" = v2, env "n" = n at *
  obtain ⟨hq1, H1, H2, -, H3, -, H4, H5, H6, H7⟩ := hc
  have hn1 : -(f ^ 2 * k ^ 2) ≠ 0 := by
    rw [show -(f ^ 2 * k ^ 2) = (-1) * f ^ 2 * k ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _ H6)
  obtain rfl : v2 = -u1 ^ 2 / -(f ^ 2 * k ^ 2) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := u0 + u1 * x + f * j + f * k * I.root (v0 + v1 * x + -u1 ^ 2 / -(f ^ 2
      * k ^ 2) * x ^ 2) 2) (e := n) (r := P.pow (u0 + u1 * x + f * (j + k * I.root (v0 + v1
      * x + -u1 ^ 2 / -(f ^ 2 * k ^ 2) * x ^ 2) 2)) n) 1 0 H10 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H8, H9, hp1.1⟩

theorem rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_real : rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.HoldsForAllExponents .real := rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_complex : rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule027QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.conditions rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.body rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule001FunctionOverSqrtLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = c * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  refine (eventually_ne_zero_linear (0) (b := 1) (by norm_num) x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.conditions (undefinedAtZerosOf rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.body rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.excluded) rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.result rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule001FunctionOverSqrtLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = c * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, Hx⟩ := hF
  refine ⟨⟨⟨H7, Hx⟩, H8, Hx⟩, ⟨mul_ne_zero (H3) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hr1 : c * f ^ 2 / e ^ 2 + b * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c
      * f ^ 2 / e ^ 2) (b := b) (f := fun y => c * f ^ 2 / e ^ 2 + b * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨H, _⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hx1 : I.root (c * f ^ 2 / e ^ 2 + b * x) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hr2 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨_, H⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H6
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hr2)
  have hn2 : c ≠ 0 := fun h => H1 (by
    rw [show b * c + -1 * (c * f ^ 2 / e ^ 2) * d = c * ((b * e ^ 2 - d
        * f ^ 2) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hs1 : e ^ 2 * I.root (c * f ^ 2 / e ^ 2 + b * x) 2 ^ 2 = b * e ^ 2 * x + c * f ^ 2 := by
    rw [L.root_sq _ H7]; field_simp; ring
  have hn3 : (e ^ 2 * x) ≠ 0 := by
    rw [show (e ^ 2 * x) = x * e ^ 2 by ring]
    exact mul_ne_zero (Hx) (pow_ne_zero _ H3)
  have hd1 : (e ^ 2 * x) ≠ 0 := hn3
  have hs2 := L.root_sq _ H8
  generalize I.root (c * f ^ 2 / e ^ 2 + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  obtain rfl : b = (-(c * f ^ 2) + e ^ 2 * X1 ^ 2) / (e ^ 2
      * x) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H4).1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-((-(d * x) + X2 ^ 2) * f ^ 2) + e ^ 2 * X1 ^ 2) / (e ^ 2 * x) * (-(d
      * x) + X2 ^ 2) + -1 * ((-(d * x) + X2 ^ 2) * f ^ 2 / e ^ 2) * d = D1 at *
  generalize eD2 : e * X1 + f * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.heads rubi01_04_03Rule001FunctionOverSqrtLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.heads rubi01_04_03Rule001FunctionOverSqrtLinearExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule001FunctionOverSqrtLinearExpansion.heads rubi01_04_03Rule001FunctionOverSqrtLinearExpansion .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_off_all_cuts

theorem rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule002FunctionOverSqrtLinearExpansion.conditions rubi01_04_03Rule002FunctionOverSqrtLinearExpansion.body rubi01_04_03Rule002FunctionOverSqrtLinearExpansion.result rubi01_04_03Rule002FunctionOverSqrtLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule002FunctionOverSqrtLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : b = d * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  refine ⟨⟨H7, H8⟩, ⟨mul_ne_zero (H3) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hs1 : e ^ 2 * I.root (a + d * f ^ 2 / e ^ 2 * x) 2 ^ 2 = a * e ^ 2 + d * f ^ 2 * x := by
    rw [L.root_sq _ H7]; field_simp
  have hn2 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hd1 : e ^ 2 ≠ 0 := hn2
  have hs2 := L.root_sq _ H8
  generalize I.root (a + d * f ^ 2 / e ^ 2 * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  obtain rfl : a = (-(d * f ^ 2 * x) + e ^ 2
      * X1 ^ 2) / e ^ 2 := (eq_div_iff hd1).2 (by linear_combination -hs1)
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : d * f ^ 2 / e ^ 2 * (-(d * x) + X2 ^ 2) + -1 * ((-(d * f ^ 2 * x) + e ^ 2
      * X1 ^ 2) / e ^ 2) * d = D1 at *
  generalize eD2 : e * X1 + f * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_real : rubi01_04_03Rule002FunctionOverSqrtLinearExpansion.HoldsForAllExponents .real := rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_off_all_cuts : rubi01_04_03Rule002FunctionOverSqrtLinearExpansion.HoldsOffAllCuts .complex := rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_complex : rubi01_04_03Rule002FunctionOverSqrtLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_off_all_cuts

theorem rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.conditions rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.body rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule003FunctionOverSqrtLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : b * e ^ 2 - d * f ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : b * e ^ 2 - d * f ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine (eventually_ne_zero_linear (a * e ^ 2 - c * f ^ 2) (b := b * e ^ 2 - d
      * f ^ 2) hn2 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.conditions (undefinedAtZerosOf rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.body rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.excluded) rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.result rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule003FunctionOverSqrtLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, Hx⟩ := hF
  refine ⟨⟨⟨H8, Hx⟩, H9, Hx⟩, ?_⟩
  have hr1 : a + b * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := a) (b := b) (f := fun y => a + b * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨H, _⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H5
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne_zero H8 hr1)
  have hr2 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨_, H⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H7
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H9 hr2)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(b * x) + X1 ^ 2) * e ^ 2 + -1 * (-(d * x) + X2 ^ 2) * f ^ 2 + (b
      * e ^ 2 + -1 * d * f ^ 2) * x = D1 at *
  generalize eD2 : e * X1 + f * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.heads rubi01_04_03Rule003FunctionOverSqrtLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.heads rubi01_04_03Rule003FunctionOverSqrtLinearExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule003FunctionOverSqrtLinearExpansion.heads rubi01_04_03Rule003FunctionOverSqrtLinearExpansion .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_off_all_cuts

/-- Integrate the release rule as printed under its source conditions., with a ≠ 0. -/
def rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "p")))) (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.var "n")))), ("I2",
      (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (2)))))]
  conditions := [.eq (.var "p") (.app2 .mul (.int (2)) (.var "n")),
      .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "a") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p", "u"]
  priority := 2591
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate.conditions rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate.body rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate.result rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "d" = d, env "n" = n, env "c" = c, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨rfl, hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : c ^ 2 ≠ 0 := by
    rw [show c ^ 2 = c ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : b = d ^ 2 / c ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H9 H10 ⊢
  refine ⟨⟨H7, hp1.1, H9⟩, ⟨mul_ne_zero (H6) (H2), mul_ne_zero (H6) (H4)⟩, ?_⟩
  have hq_1 : c ^ 2 * I.root (a + d ^ 2 / c ^ 2 * P.pow x n ^ 2) 2 ^ 2 = P.pow x n ^ 2
      * d ^ 2 + a * c ^ 2 := by
    rw [L.root_sq _ H9]; field_simp; ring
  have hn2 : c ^ 2 ≠ 0 := by
    rw [show c ^ 2 = c ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn3 : -(a * c ^ 4) ≠ 0 := by
    rw [show -(a * c ^ 4) = (-1) * a * c ^ 4 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (pow_ne_zero _ H4)
  have hn4 : P.pow x n * d + c * I.root (a + d ^ 2 / c ^ 2
      * P.pow x n ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -(c ^ 2 * (-(P.pow x n * d) + c * I.root (a + d ^ 2 / c ^ 2
        * P.pow x n ^ 2) 2)) * h + c ^ 2 * hq_1)
  generalize I.root (a + d ^ 2 / c ^ 2 * P.pow x n ^ 2) 2 = Y1 at *
  linear_combination (norm := (field_simp; ring))
      (u / (a * c ^ 2 * (P.pow x n * d + c * Y1))) * hq_1

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_real : rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate.HoldsOffAllCuts .complex := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_complex : rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_off_all_cuts

theorem rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.conditions rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.body rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "d" = d, env "n" = n, env "c" = c, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : b * c ^ 2 - d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b * c ^ 2 - d ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : 2 * n ≠ 0 := by
    rw [show 2 * n = 2 * n by ring]
    exact mul_ne_zero (by norm_num) (H4)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y (2 * n) := hN.mono fun y hy => by
    obtain ⟨_, ⟨_, H, _⟩, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (a * c ^ 2) (b := b * c ^ 2 - d ^ 2) hn2 hn3 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.conditions (undefinedAtZerosOf rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.body rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.excluded) rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.result rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "d" = d, env "n" = n, env "c" = c, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, ⟨H8, H9, H10⟩, H11⟩, _, Hx⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n) (r := P.pow x m * P.pow x n) 1 1 0 H7 H8
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2] at H10 H11 Hx ⊢
  refine ⟨⟨⟨hp2.1, hp1.1, Hx⟩, ⟨H7, hp1.1, H10⟩, hp1.1, Hx⟩, ?_⟩
  have hx1 : P.pow x m ≠ 0 := (L.pow_ne H7)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hs1 := L.root_sq _ H10
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.root (a + b * X2 ^ 2) 2 = X3 at *
  obtain rfl : a = -(X2 ^ 2 * b) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(X2 ^ 2 * b) + X3 ^ 2) * c ^ 2 + (b * c ^ 2 + -1 * d ^ 2) * X2 ^ 2 = D1 at *
  generalize eD2 : d * X2 + c * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.heads rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.heads], fun E _ => ⟨rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.heads rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion.heads], fun E _ => ⟨rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_04_03Rule005XPowerOverSumOfXPowerAndSqrtBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.conditions rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.body rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : -b ≠ 0 := fun h => H2 (by linear_combination -h)
  refine (eventually_ne_zero_linear (a) (b := -b) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.conditions (undefinedAtZerosOf rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.body rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.excluded) rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.result rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, Hx⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨H, _⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hr2 : e + f * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨_, H⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hn1 : -a + b * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : a + b * x ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2) * h)
  have hn3 : (a ^ 2 + -1 * b ^ 2 * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show (a ^ 2 + -1 * b ^ 2 * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = (-1) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (-a + b * x)
        * (a + b * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero H7 hr1))) ((L.root_ne_zero H8 hr2))) (hn1)) (hn2)
  refine ⟨⟨⟨⟨H7, H8⟩, hn3⟩, ⟨H7, H8⟩, hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hr2)
  have hn4 : a ^ 2 + -1 * b ^ 2 * x ^ 2 ≠ 0 := by
    rw [show a ^ 2 + -1 * b ^ 2 * x ^ 2 = (-1) * (-a + b * x) * (a + b * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : a + b * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : a + b * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.heads rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.heads], fun E _ => ⟨rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.heads rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion.heads], fun E _ => ⟨rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.body rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.result rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "m" = m, env "u0" = u0, env "u1" = u1, env "f" = f,
      env "j" = j, env "k" = k, env "v0" = v0, env "v1" = v1, env "v2" = v2, env "n" = n at *
  obtain ⟨hq1, H1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : -(f ^ 2 * h ^ 2 * k ^ 2) ≠ 0 := by
    rw [show -(f ^ 2 * h ^ 2 * k ^ 2) = (-1) * f ^ 2 * h ^ 2 * k ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _ H3)) (pow_ne_zero _ H6)
  obtain rfl : v0 = (f ^ 2 * g ^ 2 * k ^ 2 * v2 - f ^ 2 * g * h * k ^ 2 * v1 - f ^ 2 * h ^ 2
      * j ^ 2 + 2 * f * g * h * j * u1 - 2 * f * h ^ 2 * j * u0 - g ^ 2 * u1 ^ 2 + 2 * g * h * u0
      * u1 - h ^ 2 * u0 ^ 2) / -(f ^ 2 * h ^ 2
      * k ^ 2) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := u0 + u1 * x + f * j + f * k * I.root ((f ^ 2 * g ^ 2 * k ^ 2
      * v2 - f ^ 2 * g * h * k ^ 2 * v1 - f ^ 2 * h ^ 2 * j ^ 2 + 2 * f * g * h * j * u1 - 2 * f
      * h ^ 2 * j * u0 - g ^ 2 * u1 ^ 2 + 2 * g * h * u0 * u1 - h ^ 2 * u0 ^ 2) / -(f ^ 2 * h ^ 2
      * k ^ 2) + v1 * x + v2 * x ^ 2) 2) (e := n) (r := P.pow (u0 + u1 * x + f * (j + k
      * I.root ((f ^ 2 * g ^ 2 * k ^ 2 * v2 - f ^ 2 * g * h * k ^ 2 * v1 - f ^ 2 * h ^ 2
      * j ^ 2 + 2 * f * g * h * j * u1 - 2 * f * h ^ 2 * j * u0 - g ^ 2 * u1 ^ 2 + 2 * g * h * u0
      * u1 - h ^ 2 * u0 ^ 2) / -(f ^ 2 * h ^ 2 * k ^ 2) + v1 * x + v2
      * x ^ 2) 2)) n) 1 0 H10 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H8, H9, hp1.1⟩

theorem rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_real : rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.HoldsForAllExponents .real := rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_complex : rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule013LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
