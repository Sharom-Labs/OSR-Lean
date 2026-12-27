module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #28: rewriting as the same integral. -/
theorem rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.conditions
        rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.body rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.result
        rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨(L.pow.ne_zero _ _ H10), ⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨H8, H9⟩, H10, H11⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.body rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.result rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨(L.pow.ne_zero _ _ H10), ⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨H8, H9⟩, H10, H11⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
