module

public import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-! # Split a binomial weight on a reciprocal without factoring

For a defined source `(d + e Y)/Q`, use the residuals `1/Q` and `Y/Q`.
The source itself guarantees that both residuals are defined. This does not
require either the weight or the quartic to have its advertised degree.
-/

namespace OSR.Toolkit.BinomialReciprocalSplit

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev reciprocal (Q : Expr) := Expr.pow Q (z (-1))
abbrev source (Y Q : Expr) := mul (add (v "d") (mul (v "e") Y)) (reciprocal Q)
abbrev result := add (mul (v "d") (v "I1")) (mul (v "e") (v "I2"))
abbrev residuals (Y Q : Expr) := [("I1", reciprocal Q), ("I2", mul Y (reciprocal Q))]

/-- Only distribute the binomial weight; the denominator and both source powers are unchanged. -/
theorem split {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (Y Q : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (source Y Q) result (residuals Y Q) := by
  refine L.reductionHolds_of_linear_combination rfl fun env _ t hF => ?_
  let ρ := Function.update env "x" t
  have hY : TermIsDefined I P ρ Y := hF.1.2.2
  have hQ : TermIsDefined I P ρ (reciprocal Q) := hF.2
  refine ⟨⟨hQ, ⟨hY, hQ⟩, trivial⟩, ?_, ?_⟩
  · simp [result, residuals, mul, add, v, TermIsDefined]
  · change exprValue I P (assignmentWithIntegrals I P ρ env (residuals Y Q)) result =
      exprValue I P ρ (source Y Q)
    simp only [exprValue, result, source, residuals, mul, add, v, assignmentWithIntegrals,
      List.map_cons, List.map_nil, String.reduceEq, ite_true, ite_false,
      ρ, Function.update, dite_false]
    ring

/-- The chart updates only the guard and the result. Its residual names also agree with the written split. -/
def chart (r : CalculusRule) (id : String) (Y Q : Expr) : CalculusRule :=
  { r with
    id := id
    conditions := []
    result := result
    integrals := residuals Y Q }

/-- Prove a source-preserving split in either interpretation. -/
theorem chart_holds_real {r : CalculusRule} {id : String} {Y Q : Expr}
    (hx : r.x = "x") (hs : r.shape = .antiderivRec) (hf : r.body = source Y Q) :
    (chart r id Y Q).HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simpa only [CalculusRule.HoldsOffAllCuts, chart, hx, hs, hf] using
    split InterpretationLaws.real Y Q

theorem chart_holds_complex {r : CalculusRule} {id : String} {Y Q : Expr}
    (hx : r.x = "x") (hs : r.shape = .antiderivRec) (hf : r.body = source Y Q)
    (ht : (chart r id Y Q).hasNoConstantBases = true) :
    (chart r id Y Q).HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts ht
  simpa only [CalculusRule.HoldsOffAllCuts, chart, hx, hs, hf] using
    split InterpretationLaws.complex Y Q

/-- A real written source point certifies that the unguarded split is nonvacuous. -/
theorem chart_covers_real {r : CalculusRule} {id : String} {Y Q : Expr}
    {env : String → ℝ} {t : ℝ} (hw : (CoverageReading.real .none).SourceAt r env t)
    (he : r.excluded = []) (hc : r.offCutReal = []) :
    r.CoveredByVariants [] [chart r id Y Q] .real := by
  refine ⟨by simp, ?_, ⟨.none, env, t, by simp [HeadInterpretation.Admits], hw⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    exact ⟨chart r id Y Q, by simp, by simp [chart], by simpa [CoverageReading.real, chart, he, hc, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2⟩

/-- The complex split retains both written residual slots and hence the same source reading. -/
theorem chart_covers_complex {r : CalculusRule} {id : String} {Y Q : Expr}
    {env : String → ℂ} {t : ℂ} (hw : (CoverageReading.complex .none).SourceAt r env t)
    (he : r.excluded = []) (hc : r.offCutComplex = []) (hh : r.residualIntegralHoles = ["I1", "I2"]) :
    r.CoveredByVariants [] [chart r id Y Q] .complex := by
  refine ⟨by simp, ?_, ⟨.none, env, t, by simp [HeadInterpretation.Admits], hw⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    refine ⟨chart r id Y Q, by simp, by simp [chart], ?_⟩
    simpa only [CoverageReading.complex, chart, he, hc, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, List.map_cons, List.map_nil] using
      (show ∀ᶠ u in nhds t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex [r.x, "I1", "I2"]
        (Function.update env r.x u) r.body by
          simpa only [CoverageReading.complex, CalculusRule.varyingVariables, hh] using ht.2)

end OSR.Toolkit.BinomialReciprocalSplit
