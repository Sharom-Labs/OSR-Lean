module

public import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-!
# Lower a trinomial power without a polynomial degree divisor

Write `Q = a + b X + c Y`. For a regular source `W Q^p`, the integer
shift gives three residuals `W Q^(p−1)`, `W X Q^(p−1)` and `W Y Q^(p−1)`.
The scalar coefficients are `a`, `b` and `c`. No degree or leading
coefficient is evaluated, and the weight need not be a polynomial.
-/

namespace OSR.Toolkit.TrinomialOrderSplitting

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev trinomial (X Y : Expr) := add (add (v "a") (mul (v "b") X)) (mul (v "c") Y)
abbrev source (W X Y : Expr) := mul W (.pow (trinomial X Y) (v "p"))
abbrev lowered (X Y : Expr) := Expr.pow (trinomial X Y) (add (v "p") (z (-1)))
abbrev result := add (add (mul (v "a") (v "I1")) (mul (v "b") (v "I2"))) (mul (v "c") (v "I3"))
abbrev integrals (W X Y : Expr) := [("I1", mul W (lowered X Y)),
  ("I2", mul (mul W X) (lowered X Y)), ("I3", mul (mul W Y) (lowered X Y))]

/-- Each residual keeps the original base and shifts its power by an integer. -/
theorem split {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (W X Y : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (source W X Y) result (integrals W X Y) := by
  refine L.reductionHolds_of_linear_combination (by rfl) ?_
  intro env _ t hF
  let ρ := Function.update env "x" t
  obtain ⟨hW, ⟨⟨_, _, hX⟩, _, hY⟩, _, hQ⟩ := hF
  have hQ' : P.powDefined (exprValue I P ρ (trinomial X Y)) (env "p") :=
    hQ.resolve_left (by simp [v, Expr.closed])
  have hLower : TermIsDefined I P ρ (lowered X Y) := by
    refine ⟨⟨⟨trivial, trivial, hX⟩, trivial, hY⟩, ⟨trivial, trivial⟩, .inr ?_⟩
    simpa [ρ, exprValue, Function.update, v, z, add] using L.pow.defined_add_neg_one hQ'
  refine ⟨⟨⟨hW, hLower⟩, ⟨⟨hW, hX⟩, hLower⟩, ⟨⟨hW, hY⟩, hLower⟩, trivial⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial, trivial⟩, ?_⟩
  have he := L.pow.pow_eq_sub_one_mul (env "p") (L.pow.ne_zero _ _ hQ')
  rw [sub_eq_add_neg] at he
  change P.pow (exprValue I P ρ (trinomial X Y)) (env "p") = _ at he
  simp only [result, source, lowered, integrals, exprValue, assignmentWithIntegrals, v, z, add, mul,
    ρ, Function.update, Int.cast_neg, Int.cast_one, String.reduceEq, ite_false, ite_true, dite_false, dite_true] at he ⊢
  rw [he]
  ring

/-- A replacement with no degree tests and no exclusions beyond those of its source. -/
def chart (r : CalculusRule) (chartId : String) (W X Y : Expr) : CalculusRule :=
  { r with
    id := chartId
    conditions := []
    result := result
    integrals := integrals W X Y
    excluded := []
    offCutReal := []
    offCutComplex := [] }

/-- Real splitting works for every interpretation of the original weight. -/
theorem chart_holds_real {r : CalculusRule} {chartId : String} {W X Y : Expr}
    (hx : r.x = "x") (hs : r.shape = .antiderivRec) (hF : r.body = source W X Y) :
    (chart r chartId W X Y).HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, chart, hx, hs, hF] using
    split (InterpretationLaws.realWithHeads E) W X Y

/-- Complex splitting uses the original radicand wherever its principal power is regular. -/
theorem chart_holds_complex {r : CalculusRule} {chartId : String} {W X Y : Expr}
    (hx : r.x = "x") (hs : r.shape = .antiderivRec) (hF : r.body = source W X Y)
    (hcut : (chart r chartId W X Y).hasNoConstantBases = true) :
    (chart r chartId W X Y).HoldsForAllExponentsWithHeads [] .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads hcut
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, chart, hx, hs, hF] using
    split (InterpretationLaws.complexWithHeads E) W X Y

/-- As the source is unchanged and the chart has no extra guards, a real witness suffices for coverage. -/
theorem chart_covers_real {r : CalculusRule} {chartId : String} {W X Y : Expr} {heads : List HeadSemantics}
    {E₀ : HeadInterpretation ℝ} {env : String → ℝ} {t : ℝ}
    (hE₀ : E₀.Admits HeadSemantics.real heads) (hw : (CoverageReading.real E₀).SourceAt r env t) :
    r.CoveredByVariants heads [chart r chartId W X Y] .real := by
  refine ⟨by simp, ?_, ⟨E₀, env, t, hE₀, hw⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    exact ⟨chart r chartId W X Y, by simp, by simp [chart], ht.2⟩

/-- The extra residual holes do not change the complex source reading when every source base varies. -/
theorem chart_covers_complex {r : CalculusRule} {chartId : String} {W X Y : Expr} {heads : List HeadSemantics}
    {E₀ : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ}
    (hE₀ : E₀.Admits HeadSemantics.complex heads) (hw : (CoverageReading.complex E₀).SourceAt r env t)
    (hF : r.body.hasNoConstantBases r.varyingVariables = true) :
    r.CoveredByVariants heads [chart r chartId W X Y] .complex := by
  refine ⟨by simp, ?_, ⟨E₀, env, t, hE₀, hw⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    refine ⟨chart r chartId W X Y, by simp, by simp [chart], ?_⟩
    exact ht.2.mono fun u hu =>
      hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _
        (definedWithPowers_of_hasValueOffCuts (PrincipalValueLaws.complexWithHeads E) hF hu)

end OSR.Toolkit.TrinomialOrderSplitting
