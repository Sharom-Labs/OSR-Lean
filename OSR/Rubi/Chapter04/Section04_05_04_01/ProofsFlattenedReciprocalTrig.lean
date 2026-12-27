module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedOffCutFactor
public import OSR.Toolkit.FlattenedReciprocalTrig
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Flatten nested powers of scaled secant and cosecant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "m") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.1 #28: flattened order over ℂ" }

noncomputable def rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.heads "b" "a" "m" ComplexFunctions.sec

theorem rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv false) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "m") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.1 #29: flattened order over ℂ" }

noncomputable def rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.heads "b" "a" "m" ComplexFunctions.csc

theorem rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv false) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "m") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.1 #30: flattened order over ℂ" }

noncomputable def rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.heads "b" "a" "m" ComplexFunctions.sec

theorem rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv false) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "m") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.1 #31: flattened order over ℂ" }

noncomputable def rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.heads "b" "a" "m" ComplexFunctions.csc

theorem rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv false) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

end OSR.Rubi
