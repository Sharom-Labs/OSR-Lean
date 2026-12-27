module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedOffCutFactor
public import OSR.Toolkit.FlattenedReciprocalTrig
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Flatten nested powers of scaled secant and cosecant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "n") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.2 #45: flattened order over ℂ" }

noncomputable def rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder.heads "d" "c" "n" ComplexFunctions.sec

theorem rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv true) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    have hone : (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inr ⟨by assumption, 1, hone⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "n") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.2 #46: flattened order over ℂ" }

noncomputable def rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder.heads "d" "c" "n" ComplexFunctions.csc

theorem rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv true) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    have hone : (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inr ⟨by assumption, 1, hone⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "n") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.2 #47: flattened order over ℂ" }

noncomputable def rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder.heads "d" "c" "n" ComplexFunctions.sec

theorem rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv true) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    have hone : (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inr ⟨by assumption, 1, hone⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

/-- Flatten the nested power wherever the replacement power is defined. -/
def rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder : CalculusRule :=
  { rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
    conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "n") (.var "p")))]
    offCutComplex := []
    description := "RUBI 4.5.4.2 #48: flattened order over ℂ" }

noncomputable def rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.heads : List HeadSemantics := []

theorem rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder_holds_complex :
    rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  flatten_reciprocal_trig rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder.heads "d" "c" "n" ComplexFunctions.csc

theorem rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder_instance :
    IntegralCutPointInstance rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts.offCutComplex.head! (flattenedReciprocalTrigEnv true) 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCutsFlattenedOrder, rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingAwayFromBranchCuts]
  all_goals norm_num [flattenedReciprocalTrigEnv, intValue?_eq_some_iff, -Filter.eventually_and]
  · exact Or.inr ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have htwo : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    have hone : (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
    filter_upwards [flattened_reciprocal_trig_sample_near] with x
      ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inr ⟨by assumption, 2, htwo⟩
      | exact Or.inr ⟨by assumption, 1, hone⟩
      | exact Or.inl (Or.inl (by assumption))
  · first | exact flattened_reciprocal_trig_sample_on_cut.1 | exact flattened_reciprocal_trig_sample_on_cut.2

end OSR.Rubi
