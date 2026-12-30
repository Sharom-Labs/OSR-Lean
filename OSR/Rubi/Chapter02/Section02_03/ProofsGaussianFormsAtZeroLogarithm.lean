module

public import OSR.Rubi.Chapter02.Section02_03.ProofsRules011To081InClosedFormPart2
public import OSR.Rubi.Chapter02.Section02_03.StatedRules010To081
import OSR.Toolkit.ComplexSquareRatioCondition
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Gaussian primitives at zero logarithm -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def zeroLogSample {K : Type} [One K] [Neg K] (negative : Bool) (s : String) : K :=
  if negative && s == "b" then -1 else 1

local macro "gaussian_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroLogSample, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Function.update, intValue?_eq_some_iff, PowerExtension.realWithHeads, Real.rpow_neg_one, Real.rpow_two, Expr.args])

local macro "gaussian_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroLogSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Function.update, intValue?_eq_some_iff,
    PowerExtension.complexWithHeads, PrincipalDomain.complex, Complex.cpow_neg_one, ComplexFunctions.sqrt, Expr.args,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

/-- The release tests do not exclude `F=1`. -/
def rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm with
    id := "integration.rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted"
    legacyId := none
    conditions := [.gt (.var "b") (.int 0)] }

def rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads

/-- The regular source at `F=1` has no written result because `log(1)=0`. -/
theorem rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted) rfl (zeroLogSample false) 1 ?_ ?_ ?_ (h.2 E hE)
  · gaussian_real [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm]
  · filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw
    gaussian_real [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, hw]
  · gaussian_real [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm]

/-- The same zero divisor remains under complex principal values. -/
theorem rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  simp only [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf] at hr
  change rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.body at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted) rfl (zeroLogSample false) 1 ?_ ?_ ?_ hr
  · gaussian_complex [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm]
  · filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw
    have htwo : ∃ k : ℤ, (2 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨2, by norm_num⟩
    have hfour : ∃ k : ℤ, (4 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨4, by norm_num⟩
    have hneg : ∃ k : ℤ, (-1 : ℂ) = ↑k ∧ (k < 0 → w ^ (2 : ℂ) ≠ 0) := ⟨-1, by simp [hw]⟩
    gaussian_complex [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, hw, htwo, hfour, hneg]
  · gaussian_complex [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm]

/-- The release tests do not exclude `F=1`. -/
def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm with
    id := "integration.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted"
    legacyId := none
    conditions := [.gt (.int 0) (.var "b")] }

def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm.heads

/-- The regular source at `F=1` has no written result because `log(1)=0`. -/
theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted) rfl (zeroLogSample true) 1 ?_ ?_ ?_ (h.2 E hE)
  · gaussian_real [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm]
  · filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw
    gaussian_real [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm, hw]
  · gaussian_real [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm]

/-- The same zero divisor remains under complex principal values. -/
theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  simp only [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf] at hr
  change rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted.body at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted) rfl (zeroLogSample true) 1 ?_ ?_ ?_ hr
  · gaussian_complex [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm]
  · filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw
    have htwo : ∃ k : ℤ, (2 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨2, by norm_num⟩
    have hfour : ∃ k : ℤ, (4 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨4, by norm_num⟩
    have hneg : ∃ k : ℤ, (-1 : ℂ) = ↑k ∧ (k < 0 → w ^ (2 : ℂ) ≠ 0) := ⟨-1, by simp [hw]⟩
    gaussian_complex [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm, hw, htwo, hfour, hneg]
  · gaussian_complex [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAsPrinted, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm]

/-- The release tests do not exclude `F=1`. -/
def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm with
    id := "integration.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted"
    legacyId := none
    conditions := [] }

def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm.heads

/-- The regular source at `F=1` has no written result because `log(1)=0`. -/
theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted_not_holds_real :
    ¬ rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted) rfl (zeroLogSample false) 1 ?_ ?_ ?_ (h.2 E hE)
  · gaussian_real [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm]
  · filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw
    gaussian_real [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm, hw]
  · gaussian_real [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm]

/-- The same zero divisor remains under complex principal values. -/
theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  simp only [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf] at hr
  change rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted.body at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted) rfl (zeroLogSample false) 1 ?_ ?_ ?_ hr
  · gaussian_complex [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm]
  · filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw
    have htwo : ∃ k : ℤ, (2 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨2, by norm_num⟩
    have hfour : ∃ k : ℤ, (4 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨4, by norm_num⟩
    have hneg : ∃ k : ℤ, (-1 : ℂ) = ↑k ∧ (k < 0 → w ^ (2 : ℂ) ≠ 0) := ⟨-1, by simp [hw]⟩
    gaussian_complex [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm, hw, htwo, hfour, hneg]
  · gaussian_complex [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAsPrinted, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm]

/-- The written nonzero root already rules out `F=1`. -/
def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors : CalculusRule :=
  { rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients with
    id := "integration.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors"
    legacyId := none
    conditions := [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.conditions[0]!, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.conditions[2]!] }

def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors.heads : List HeadSemantics := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads

theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors_holds_real :
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors.heads .real := by
  have h := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_real
  refine ⟨h.1, fun E hE env hc => h.2 E hE env ?_⟩
  intro q hq
  simp only [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hc _ (List.mem_cons_self ..)
  · have hs := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    change ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.app1 .ln (.var "F"))) (.int 2)) (.int 0)) at hs
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, intValue?_eq_some_iff] at hs ⊢
    rintro hF
    rw [hF] at hs
    simp at hs
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors_holds_complex :
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithWrittenDivisors.heads .complex := by
  refine holds_complex_antiderivative_of_implied_conditions rfl (fun E env hc q hq => ?_) rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_complex
  simp only [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hc _ (List.mem_cons_self ..)
  · have hs := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    change ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env (.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.app1 .ln (.var "F"))) (.int 2)) (.int 0)) at hs
    simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PrincipalDomain.complex,
      ComplexFunctions.sqrt, intValue?_eq_some_iff] at hs ⊢
    rintro hF
    rw [hF] at hs
    simp at hs
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- The first constant root can be zero or on the complex cut. Only the divisor root must be nonzero. -/
def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithWrittenDivisor : CalculusRule :=
  { rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithDefinedRoots with
    id := "integration.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithWrittenDivisor"
    legacyId := none
    conditions := rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithDefinedRoots.conditions.drop 1 }

def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithWrittenDivisor.heads : List HeadSemantics := rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithDefinedRoots.heads

theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithWrittenDivisor_holds_complex :
    rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithWrittenDivisor.HoldsForAllExponentsWithHeads rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithWrittenDivisor.heads .complex := by
  refine holds_complex_antiderivative_of_implied_conditions rfl (fun E env hc q hq => ?_) rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithDefinedRoots_holds_complex
  simp only [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithDefinedRoots, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · have hF := hc _ (List.mem_cons_self ..)
    simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PrincipalDomain.complex,
      ComplexFunctions.sqrt, intValue?_eq_some_iff] at hF ⊢
    exact hF.1
  · exact hc _ (List.mem_cons_self ..)

end OSR.Rubi
