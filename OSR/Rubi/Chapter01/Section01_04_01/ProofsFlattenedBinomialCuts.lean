module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_04_01.ProofsLocallyConstantFactor
import OSR.Toolkit.AnalyticReductionsWithRetainedCuts
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # Flattening powers of binomials across their cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def flattenBinomialSample (s : String) : ℂ := if s = "a" then 0 else if s = "c" then 2 else 1

def flattenSecondBinomialSample (s : String) : ℂ := if s = "c" then 0 else if s = "a" then 2 else 1

/-- The old cut is unnecessary if the flattened order is integral, or the inner power already enforces it. -/
def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut : CalculusRule :=
  { rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting with
    id := "integration.rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut"
    conditions := .or (.nint (.var "q")) (.int (.app2 .mul (.var "p") (.var "q"))) :: rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut.heads : List HeadSemantics := rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut.heads rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  have hh := reduction_holds_retaining_cuts_of_defined (E := E) (ds := rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut.conditions)
    (ks := rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut.offCutComplex) (by decide) (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2
  refine (hh ?_).2
  intro env hc t hF
  obtain ⟨hF, hcuts⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF
  slope_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut] at hc ⊢
  slope_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting] at hF ⊢
  have hp := complex_power_defined_of_nonintegral_or_integral hF.1.2 hc.1
  have inv := L.pow.defined_neg_one (PowerEquals.self hp |>.ne_zero L)
  exact ⟨⟨hF, ⟨⟨hF.1.1, hp⟩, .inr inv⟩⟩, hF.1.1, hp⟩

theorem rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut_instance :
    IntegralCutPointInstance rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.offCutComplex[0]! flattenBinomialSample (-1) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFlattenedBinomialAcrossCut, rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting]
  all_goals norm_num [flattenBinomialSample, flattenSecondBinomialSample, intValue?_eq_some_iff]
  all_goals first | exact Or.inr ⟨1, by norm_num⟩ | exact ⟨1, by norm_num⟩

/-- The old cut is unnecessary if the flattened order is integral, or the inner power already enforces it. -/
def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut : CalculusRule :=
  { rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting with
    id := "integration.rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut"
    conditions := .or (.nint (.var "q")) (.int (.app2 .mul (.var "p") (.var "q"))) :: rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.heads : List HeadSemantics := rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.heads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  have hh := reduction_holds_retaining_cuts_of_defined (E := E) (ds := rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.conditions)
    (ks := rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.offCutComplex) (by decide) (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2
  refine (hh ?_)
  intro env hc t hF
  obtain ⟨hF, hcuts⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF
  have hb := (hcuts _ (by simp [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut, rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] : rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.offCutComplex[1]! ∈ rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.offCutComplex)).2
  simp only [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting, List.getElem!_cons_zero, List.getElem!_cons_succ] at hb
  slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hb
  slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut] at hc ⊢
  slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hF ⊢
  have hp := complex_power_defined_of_nonintegral_or_integral hF.1.1.2 hc.1
  have dp : (PowerExtension.complexWithHeads E).powDefined _ (env "p" * env "r") := Or.inl hb
  have inv := L.pow.defined_neg_one (mul_ne_zero (PowerEquals.self hp |>.ne_zero L) (PowerEquals.self dp |>.ne_zero L))
  exact ⟨⟨hF, ⟨⟨⟨hF.1.1.1, hp⟩, hF.1.2.1, dp⟩, .inr inv⟩⟩, ⟨hF.1.1.1, hp⟩, hF.1.2.1, dp⟩

theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut_instance :
    IntegralRetainedCutPoint rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.offCutComplex[0]! flattenBinomialSample := by
  apply integral_retained_cut_point rfl (by analytic_power_expression) (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFlattenedBinomialAcrossCut, rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting]
  all_goals norm_num [flattenBinomialSample, flattenSecondBinomialSample, intValue?_eq_some_iff]
  all_goals first | exact Or.inr ⟨1, by norm_num⟩ | exact ⟨1, by norm_num⟩

/-- The old cut is unnecessary if the flattened order is integral, or the inner power already enforces it. -/
def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut : CalculusRule :=
  { rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut"
    conditions := .or (.nint (.var "s")) (.int (.app2 .mul (.var "q") (.var "s"))) :: rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.offCutComplex.take 1 }

noncomputable def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.heads : List HeadSemantics := rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.heads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  have hh := reduction_holds_retaining_cuts_of_defined (E := E) (ds := rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.conditions)
    (ks := rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.offCutComplex) (by decide) (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2
  refine (hh ?_)
  intro env hc t hF
  obtain ⟨hF, hcuts⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF
  have hb := (hcuts _ (by simp [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut, rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] : rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.offCutComplex[0]! ∈ rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut.offCutComplex)).2
  simp only [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting, List.getElem!_cons_zero, List.getElem!_cons_succ] at hb
  slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hb
  slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut] at hc ⊢
  slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hF ⊢
  have hp := complex_power_defined_of_nonintegral_or_integral hF.2.1.2 hc.1
  have dp : (PowerExtension.complexWithHeads E).powDefined _ (env "p" * env "r") := Or.inl hb
  have inv := L.pow.defined_neg_one (mul_ne_zero (PowerEquals.self dp |>.ne_zero L) (PowerEquals.self hp |>.ne_zero L))
  exact ⟨⟨hF, ⟨⟨⟨hF.1.1.1, dp⟩, hF.2.1.1, hp⟩, .inr inv⟩⟩, ⟨hF.1.1.1, dp⟩, hF.2.1.1, hp⟩

theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut_instance :
    IntegralRetainedCutPoint rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.offCutComplex[1]! flattenSecondBinomialSample := by
  apply integral_retained_cut_point rfl (by analytic_power_expression) (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFlattenedBinomialAcrossCut, rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting]
  all_goals norm_num [flattenBinomialSample, flattenSecondBinomialSample, intValue?_eq_some_iff]
  all_goals first | exact Or.inr ⟨1, by norm_num⟩ | exact ⟨1, by norm_num⟩

end OSR.Rubi
