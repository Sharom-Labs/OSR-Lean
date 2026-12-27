module

public import OSR.Rubi.Chapter03.Section03_01_03.ProofsPartsWithMonomialLogChart
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsPartsWithMonomialLogChart
public import OSR.Rubi.Chapter03.Section03_01_05.ProofsPartsWithMonomialLogChart
import OSR.Rubi.Chapter03.StationaryLogarithmCuts

@[expose] public section

/-! # The explicit cut of a stationary monomial logarithm -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts])

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts])

end OSR.Rubi
