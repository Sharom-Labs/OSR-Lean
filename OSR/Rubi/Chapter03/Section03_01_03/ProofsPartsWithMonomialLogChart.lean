module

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

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

end OSR.Rubi
