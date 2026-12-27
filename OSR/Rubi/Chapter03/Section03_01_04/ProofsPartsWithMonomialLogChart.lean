module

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

theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart : CalculusRule := { rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart"
    description := "Integration by parts with a scaled monomial logarithm on its slit chart"
    offCutComplex := [monomialLogArgument]
    conditions := [monomialLogChart] }

def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads : List HeadSemantics := rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_complex :
    rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex := by
  apply holdsForAllExponentsWithHeads_shared_integrals_off_branch_cuts (by decide)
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

end OSR.Rubi
