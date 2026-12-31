module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsNormalizedComplexAffineFactorChart
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The stationary first factor in the written quartic factorization

The resultant may vanish when the first binomial has zero slope.
The printed quotient still divides by that slope. At nonzero slope, group
the factorization inside the original principal power. At zero slope the
source forces the leading coefficient to vanish, so the remaining powered
trinomial is only affine in the coordinate.
-/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The three written mathematical selectors, without the added coefficient tests. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.id ++ "AsPrinted"
    conditions := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions.take 3
    offCutComplex := [] }

abbrev affineV := Expr.var
abbrev affineAdd := Expr.app2 .add
abbrev affineMul := Expr.app2 .mul
abbrev stationaryQuarticWeight := groupedQuarticWeight (affineV "u")
abbrev remainingAffine := affineAdd (affineV "a") (affineMul (affineV "b") groupedQuarticCoordinate)
abbrev stationaryQuarticTests : List Condition := [.eq (affineV "c") (.int 0)]

/-- Remove the vanished leading term while retaining the original principal powers. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient : CalculusRule :=
  { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.id ++ "AtZeroLeadingCoefficient"
    conditions := stationaryQuarticTests
    integrals := [("I1", affineMul stationaryQuarticWeight (.pow remainingAffine (affineV "p")))]
    offCutComplex := [] }

private theorem stationary_quartic_holds {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient.conditions rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient.body rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient.result rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient.integrals := by
  refine L.reductionHolds_of_linear_combination rfl fun env hc t ht => ?_
  have hc0 : env "c" = 0 := by
    simpa [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient, stationaryQuarticTests, affineV, AllConditionsHold, ConditionHolds,
      TermIsDefined, exprValue] using hc
  refine ⟨⟨⟨ht.1, ?_⟩, trivial⟩, trivial, ?_⟩
  · simpa [remainingAffine, affineAdd, affineMul, affineV, groupedQuarticCoordinate,
      TermIsDefined, Expr.closed, exprValue, Function.update, hc0] using
      And.intro ht.2.1.1 ht.2.2
  · simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, remainingAffine, affineAdd, affineMul, affineV,
      groupedQuarticWeight, stationaryQuarticWeight, groupedQuarticCoordinate, exprValue, assignmentWithIntegrals,
      Function.update, hc0]

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient_holds_complex :
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| stationary_quartic_holds InterpretationLaws.complex

private def stationaryWitness (s : String) : ℂ :=
  if s = "c" ∨ s = "e" then 0 else if s = "n2" then 2 else 1

local macro "read_affine_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,
    stationaryWitness, HasValueOffCuts, ConditionHoldsWithPrincipalValues, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, evalWithPowers, Expr.variesWith, Expr.varList, intValue?_eq_some_iff,
    Function.update, Complex.cpow_natCast, Complex.cpow_neg_one, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles])

private theorem stationary_source :
    (CoverageReading.complex .none).SourceAt rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted stationaryWitness 1 := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, stationaryWitness,
      CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complex,
      PowerExtension.complexWithHeads, PrincipalDomain.complex, Complex.cpow_natCast, intValue?_eq_some_iff]
  · have hc : ContinuousAt (fun t : ℂ => 1+t) 1 := by fun_prop
    have hs : ∀ᶠ t in 𝓝 (1 : ℂ), 1+t ∈ Complex.slitPlane :=
      hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num : (1+1 : ℂ) ∈ Complex.slitPlane))
    filter_upwards [hs, eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with t hS ht
    read_affine_witness [ht, hS, Complex.one_mem_slitPlane]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩

/-- At zero slope and zero leading coefficient the resultant vanishes and the
source is regular near `x=1`, but the written residual requires `c/e`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted) rfl
    stationaryWitness 1 stationary_source.1 stationary_source.2 (rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted.integrals.head!)
    (by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting]) ?_
  read_affine_witness [Complex.slitPlane]

/-- The grouped nonstationary chart and the affine stationary chart cover the written range. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted_covered_by_variants_complex :
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted.CoveredByVariants [] [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower] .complex := by
  refine ⟨by simp, ?_, ⟨.none, stationaryWitness, 1, by simp [HeadInterpretation.Admits], stationary_source⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env x h
    let a0 := affineV "a"
    let b0 := affineV "b"
    let c0 := affineV "c"
    let d0 := affineV "d"
    let e0 := affineV "e"
    let z0 := Expr.int 0
    let sq := fun s => Expr.pow s (.int 2)
    let zeroAtRoot : Condition := .eq (affineAdd (affineAdd (affineMul c0 (sq d0))
      (affineMul (affineMul (affineMul (.int (-1)) b0) d0) e0)) (affineMul a0 (sq e0))) z0
    let squaredOrder : Condition := .eq (affineV "n2") (affineMul (.int 2) (affineV "n"))
    have hR := h.1 zeroAtRoot (by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, zeroAtRoot, sq, a0,b0,c0,d0,e0,z0, affineV, affineAdd, affineMul])
    have h2 := h.1 squaredOrder (by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, squaredOrder, affineV, affineMul])
    by_cases he : env "e" = 0
    · have hd : env "d" ≠ 0 := by
        intro hd
        have hF := h.2.self_of_nhds
        simp [CoverageReading.complex, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAsPrinted, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,
          HasValueOffCuts, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
          PowerExtension.complexWithHeads, PowerExtension.complex, Function.update, he, hd, Complex.slitPlane] at hF
      have hC : env "c" * env "d"^2 = 0 := by
        simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, evalWithPowers, zeroAtRoot, sq,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
          PowerExtension.complex, Complex.cpow_natCast, a0,b0,c0,d0,e0,z0, affineV, affineAdd, affineMul, he] using hR.2.2
      have hc : env "c" = 0 := (mul_eq_zero.mp hC).resolve_right (pow_ne_zero _ hd)
      refine ⟨rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient, by simp, ?_, h.2⟩
      intro c hc'
      simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroLeadingCoefficient, stationaryQuarticTests] at hc'
      subst c
      exact ⟨trivial, trivial, by simpa [affineV, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using hc⟩
    · refine ⟨rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower, by simp, ?_, h.2⟩
      intro c hc
      simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower, groupedQuarticConditions,
        affineRootConditions, zeroAtRoot, squaredOrder, sq, a0,b0,c0,d0,e0,z0, affineV, affineAdd, affineMul] at hc
      rcases hc with rfl | rfl | rfl
      · exact h2
      · exact hR
      · exact ⟨trivial, trivial, by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using he⟩

end OSR.Rubi
