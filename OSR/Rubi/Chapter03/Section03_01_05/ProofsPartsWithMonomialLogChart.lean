module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_05.ProofsWithoutSelectionConditions
public import OSR.Toolkit.MonomialLogCut
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Weighted monomial logarithms by parts on the complex slit chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads]) rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads]) rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

end OSR.Rubi
