module

public import OSR.Rubi.Chapter03.Section03_03.ProofsWithoutSelectionConditions
public import OSR.Toolkit.AffinePowerLogCut
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Parts of weighted logarithms with one or two arguments -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart : CalculusRule := { rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart"
    offCutComplex := [affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart] }

def rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart_holds_complex :
    rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads])
  · intro E _
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart])
      (by simp [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart])
  · intro E _ env _
    exact rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions])

def rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart : CalculusRule := { rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart"
    offCutComplex := [secondaryMonomialLogArgument, affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, secondaryMonomialLogChart] }

def rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_holds_complex :
    rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads])
  · intro E _
    apply branchCutsAreThin_cons_secondary_monomial_log (hsub := by decide) (hchart := by simp [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
      (by simp [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
  · intro E _ env _
    exact rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions])

def rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart : CalculusRule := { rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart"
    offCutComplex := [secondaryMonomialLogArgument, affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, secondaryMonomialLogChart] }

def rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_holds_complex :
    rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads])
  · intro E _
    apply branchCutsAreThin_cons_secondary_monomial_log (hsub := by decide) (hchart := by simp [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
      (by simp [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
  · intro E _ env _
    exact rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions])

def rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart : CalculusRule := { rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart"
    offCutComplex := [affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart] }

def rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart_holds_complex :
    rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads])
  · intro E _
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart])
      (by simp [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithLogarithmChart])
  · intro E _ env _
    exact rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions])

def rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart : CalculusRule := { rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart"
    offCutComplex := [secondaryMonomialLogArgument, affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, secondaryMonomialLogChart] }

def rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_holds_complex :
    rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads])
  · intro E _
    apply branchCutsAreThin_cons_secondary_monomial_log (hsub := by decide) (hchart := by simp [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
      (by simp [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
  · intro E _ env _
    exact rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions])

def rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart : CalculusRule := { rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart"
    offCutComplex := [secondaryMonomialLogArgument, affinePowerLogArgument]
    conditions := [affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, secondaryMonomialLogChart] }

def rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart_holds_complex :
    rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart.heads])
  · intro E _
    apply branchCutsAreThin_cons_secondary_monomial_log (hsub := by decide) (hchart := by simp [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
    refine affine_power_log_cut_thin E (by decide) (by simp [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
      (by simp [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithLogarithmChart])
  · intro E _ env _
    exact rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions])

end OSR.Rubi
