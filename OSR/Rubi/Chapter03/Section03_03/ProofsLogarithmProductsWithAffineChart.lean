module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
public import OSR.Toolkit.AffinePowerLogCut
import Mathlib.Data.String.Basic
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Reduce products of logarithms without selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart : CalculusRule := { rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy with
    id := "integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart"
    offCutComplex := [secondaryMonomialLogArgument, affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, secondaryMonomialLogChart] }

def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads : List HeadSemantics := []

private theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.conditions
        rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.body rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.result
        rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨(L.pow.ne_zero _ _ H10), ⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨H8, H9⟩, H10, H11⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hf0 := left_ne_zero_of_mul (lc.ln_ne _ H9)
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H11)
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

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads], fun E _ =>
    rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads])
    (fun E _ => by
    apply branchCutsAreThin_cons_secondary_monomial_log (hsub := by decide) (hchart := by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart])
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart])
      (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart]))
    fun E _ => rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads]) rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_off_all_cuts

def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart : CalculusRule := { rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction with
    id := "integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart"
    offCutComplex := [secondaryMonomialLogArgument, affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, secondaryMonomialLogChart] }

def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads : List HeadSemantics := []

private theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.conditions rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.body rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.result rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨(L.pow.ne_zero _ _ H10), ⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨H8, H9⟩, H10, H11⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hf0 := left_ne_zero_of_mul (lc.ln_ne _ H9)
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H11)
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

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads], fun E _ =>
    rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads])
    (fun E _ => by
    apply branchCutsAreThin_cons_secondary_monomial_log (hsub := by decide) (hchart := by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart])
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart])
      (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart]))
    fun E _ => rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart.heads]) rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_off_all_cuts

def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart : CalculusRule := { rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction with
    id := "integration.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart"
    offCutComplex := [affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart] }

def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads : List HeadSemantics := []

private theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.conditions rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.body rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.result rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsDifferentiableTerm] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g at *
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H10⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H7, H10⟩, H7, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H10)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads], fun E _ =>
    rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads])
    (fun E _ => by
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart])
      (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart]))
    fun E _ => rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart.heads]) rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionWithLogarithmChart_holds_off_all_cuts

def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart : CalculusRule := { rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy with
    id := "integration.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart"
    offCutComplex := [affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart] }

def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads : List HeadSemantics := []

private theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.conditions rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.body
        rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.result rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g at *
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H10⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H7, H10⟩, H7, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H10)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads], fun E _ =>
    rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads])
    (fun E _ => by
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart])
      (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart]))
    fun E _ => rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart.heads]) rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmChart_holds_off_all_cuts

end OSR.Rubi
