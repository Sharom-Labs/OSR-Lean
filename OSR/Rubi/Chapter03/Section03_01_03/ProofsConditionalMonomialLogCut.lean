module

public import OSR.Rubi.Chapter03.Section03_01_03.ProofsPartsWithMonomialLogChart
public import OSR.Rubi.Chapter03.StationaryLogarithmCuts
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts

@[expose] public section
noncomputable section

/-! # Monomial logarithms with a conditional scale restriction

The scale may lie on the negative real axis whenever the argument moves.
The refutations explain why the chart whose cut list includes the logarithm
argument must still rule out a stationary argument on that axis.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut : CalculusRule :=
  { rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart with
    id := "integration.rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut"
    legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:17"
    conditions := [.or (.ne (.var "n") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads : List HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_holds_complex : rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.HoldsForAllExponentsWithHeads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_of_constants_off_cut (cs := [monomialLogChart]) (by decide)
      (by simp [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
      rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_instance : MovingMonomialLogInstance rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads := by
  apply movingMonomialLogInstance_of_domain rfl rfl rfl
  monomial_parts_domain with movingMonomialSample near (-1) [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts]

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts])

def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut : CalculusRule :=
  { rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart with
    id := "integration.rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:19"
    conditions := [.or (.ne (.var "n") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads : List HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_holds_complex : rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.HoldsForAllExponentsWithHeads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_of_constants_off_cut (cs := [monomialLogChart]) (by decide)
      (by simp [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
      rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_instance : MovingMonomialLogInstance rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads := by
  apply movingMonomialLogInstance_of_domain rfl rfl rfl
  monomial_parts_domain with movingMonomialSample near (-1) [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts]

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts])

def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut : CalculusRule :=
  { rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart with
    id := "integration.rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut"
    legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:18"
    conditions := [.or (.ne (.var "n") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads : List HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_holds_complex : rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_of_constants_off_cut (cs := [monomialLogChart]) (by decide)
      (by simp [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
      rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_instance : MovingMonomialLogInstance rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads := by
  apply movingMonomialLogInstance_of_domain rfl rfl rfl
  monomial_parts_domain with movingMonomialSample near (-1) [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts]

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts])

def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut : CalculusRule :=
  { rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart with
    id := "integration.rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut"
    legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:20"
    conditions := [.or (.ne (.var "n") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads : List HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_holds_complex : rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_of_constants_off_cut (cs := [monomialLogChart]) (by decide)
      (by simp [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads])
      rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut_instance : MovingMonomialLogInstance rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut.heads := by
  apply movingMonomialLogInstance_of_domain rfl rfl rfl
  monomial_parts_domain with movingMonomialSample near (-1) [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithConditionalMonomialLogCut, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts]

/-- complex: with c=-1, n=e=0 and every other parameter 1, the integrand has a value near 1,
but every point is removed by the explicit cut of the stationary argument `c*x^n=-1`. -/
theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_not_holds_complex :
    ¬ rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.HoldsForAllExponentsWithHeads
      rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart.heads .complex :=
  not_holds_of_stationary_monomial_sample rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart_holds_off_all_cuts.1
    rfl rfl (List.mem_cons_self ..) (by decide) (by
      monomial_parts_domain with stationaryMonomialSample near 1 [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithMonomialLogChart, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts])

end OSR.Rubi
