module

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

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

end OSR.Rubi
