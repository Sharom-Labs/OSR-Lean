module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_03.ProofsWithoutSelectionConditions
public import OSR.Toolkit.MonomialLogCut
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Weighted monomial logarithms by parts on the complex slit chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts :
    rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsOffAllCutsWithHeads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
  · intro E _
    refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
      monomial_log_chart_slit E env (h _ (List.mem_cons_self ..))
    simp only [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
    exact ⟨by tauto, by tauto⟩
  · intro E _ env _
    exact rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.withConstantsOffCut with id := "integration.rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads]) rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

end OSR.Rubi
