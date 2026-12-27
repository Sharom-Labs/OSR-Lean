module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
public import OSR.Toolkit.AffinePowerLogCut
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Arbitrary log powers in affine integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction with
    id := "integration.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts"
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed "h" "m", affinePowerLogZeroSlopeChartNamed "h" "i" "j" "m"]
    offCutComplex := [affinePowerLogArgumentNamed "h" "i" "j" "m", affinePowerLogArgument] }

def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.conditions rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.body rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.result rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := p + -1 * 1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) p * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hprev := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := -1 + p)
    (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) p * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹)
    1 (-1) H12 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨⟨H10, H11⟩, H12⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨H10, H11⟩, hp5.1⟩, H13, H14⟩,
      (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩

  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H11)
  have hh0 := left_ne_zero_of_mul (lc.ln_ne _ H14)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize P.pow (a + b * X3) p = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring_nf

  simp only [hprev.2]
  field_simp

  ring

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_off_all_cuts :
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsOffAllCutsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads])
  · intro E _
    refine branchCutsAreThin_cons (affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])
      (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])) ?_
    exact affine_power_log_cut_thin_named E (c := "h") (d := "i") (e := "j") (n := "m")
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts]) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])
  · intro E _
    exact rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.withConstantsOffCut with id := "integration.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads]) rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_off_all_cuts

def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy with
    id := "integration.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts"
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed "h" "m", affinePowerLogZeroSlopeChartNamed "h" "i" "j" "m"]
    offCutComplex := [affinePowerLogArgumentNamed "h" "i" "j" "m", affinePowerLogArgument] }

def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.conditions rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.body
        rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.result rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := p + -1 * 1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) p * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hprev := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := -1 + p)
    (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) p * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹)
    1 (-1) H12 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨⟨H10, H11⟩, H12⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨H10, H11⟩, hp5.1⟩, H13, H14⟩,
      (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩

  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H11)
  have hh0 := left_ne_zero_of_mul (lc.ln_ne _ H14)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize P.pow (a + b * X3) p = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring_nf

  simp only [hprev.2]
  field_simp

  ring

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_off_all_cuts :
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.HoldsOffAllCutsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads])
  · intro E _
    refine branchCutsAreThin_cons (affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts])
      (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts])) ?_
    exact affine_power_log_cut_thin_named E (c := "h") (d := "i") (e := "j") (n := "m")
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts]) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts])
  · intro E _
    exact rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderChartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.withConstantsOffCut with id := "integration.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderChartsWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderChartsWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderChartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderChartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderChartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderChartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads]) rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_off_all_cuts

def rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction with
    id := "integration.rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts"
    conditions := [.ne (.app2 .add (.var "r") (.int 1)) (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, affinePowerLogZeroOrderChartNamed "h" "m", affinePowerLogZeroSlopeChartNamed "h" "i" "j" "m"]
    offCutComplex := [affinePowerLogArgumentNamed "h" "i" "j" "m", affinePowerLogArgument] }

def rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.conditions rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.body rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.result rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "r" = r, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "n" = n, env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16, H17⟩ := hF
  have hp2 := L.shift (v := x) (e := r + 1) (r := P.pow x r * x) 1 1 H12 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := r + 1 + -1) (r := P.pow x r) 1 0 H12 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2]
  have hp8 := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := p + -1 * 1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) p * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹) 1 (-1) H15 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hprev := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := -1 + p)
    (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) p * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹)
    1 (-1) H15 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp8.2]
  have hn2 := hc.1
  refine ⟨⟨⟨⟨hp2.1, ⟨H13, H14⟩, H15⟩, (L.pow.ne_zero _ _ H16)⟩, ⟨⟨hp2.1, ⟨H13, H14⟩, hp8.1⟩, H16,
      H17⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨⟨hp2.1, ⟨H13, H14⟩, H15⟩, H16, H17⟩, hn2⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl, fun _ => FunctionHasDerivativeAt.ln lc H17 rfl⟩, ?_⟩

  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H14)
  have hh0 := left_ne_zero_of_mul (lc.ln_ne _ H17)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H13)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H16)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H16)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize P.pow x r = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize P.pow (a + b * X4) p = X5 at *
  generalize I.ln (h₀ * X2) = X6 at *
  generalize eD1 : a + b * X4 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  generalize eD4 : r + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring_nf

  simp only [hprev.2]
  field_simp

  ring

theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_off_all_cuts :
    rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsOffAllCutsWithHeads rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads])
  · intro E _
    refine branchCutsAreThin_cons (affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])
      (by simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])) ?_
    exact affine_power_log_cut_thin_named E (c := "h") (d := "i") (e := "j") (n := "m")
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts]) (by simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])
  · intro E _
    exact rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.withConstantsOffCut with id := "integration.rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads

theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads]) rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_off_all_cuts

end OSR.Rubi
