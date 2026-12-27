module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsWithoutSelectionConditions
public import OSR.Toolkit.MonomialLogCut
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Weighted monomial logarithms by parts on the complex slit chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads

theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads]) rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads

theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads]) rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

end OSR.Rubi
