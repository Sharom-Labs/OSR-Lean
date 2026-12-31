module

public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # A reciprocal binomial power on the negative coordinate cut

The written normalization flattens a nested power of the coordinate into a
single power. Even where the nested power is defined, the flattened power
need not be defined on the principal complex domain. If the intercept is
zero, remove it without flattening the nested power.
-/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev reciprocalCutVar := Expr.var
abbrev reciprocalCutX := reciprocalCutVar "x"
abbrev reciprocalCutMul := Expr.app2 .mul
abbrev reciprocalCutWeight := Expr.pow (.app2 .add (reciprocalCutVar "d")
  (reciprocalCutMul (reciprocalCutVar "e") (.pow reciprocalCutX (reciprocalCutVar "n")))) (reciprocalCutVar "q")
abbrev reciprocalCutMonomial := reciprocalCutMul (reciprocalCutVar "c") (.pow reciprocalCutX (reciprocalCutVar "mn2"))

/-- The written nonintegral orders and positive coordinate order, with no added branch cut. -/
def rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_02_03_03Rule056TwoBinomialPowersRewriting with
    id := rubi01_02_03_03Rule056TwoBinomialPowersRewriting.id ++ "AsPrinted"
    conditions := rubi01_02_03_03Rule056TwoBinomialPowersRewriting.conditions.take 2 ++
      [.nint (.var "p"), .nint (.var "q"), .gt (.var "n") (.int 0)]
    offCutComplex := [] }

def rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At zero intercept keep the original nested power rather than flattening it. -/
def rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept : CalculusRule :=
  { rubi01_02_03_03Rule056TwoBinomialPowersRewriting with
    id := rubi01_02_03_03Rule056TwoBinomialPowersRewriting.id ++ "AtZeroIntercept"
    conditions := [.eq (.var "a") (.int 0)]
    result := .var "I1"
    integrals := [("I1", reciprocalCutMul reciprocalCutWeight (.pow reciprocalCutMonomial (.var "p")))]
    offCutComplex := [] }

private theorem zero_intercept_holds {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept.conditions
      rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept.body rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept.result rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept.integrals := by
  refine L.reductionHolds_of_linear_combination rfl fun env hc t ht => ?_
  have ha : env "a" = 0 := by
    simpa [rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  refine ⟨⟨?_, trivial⟩, trivial, ?_⟩
  · simpa [rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept, rubi01_02_03_03Rule056TwoBinomialPowersRewriting, reciprocalCutMul, reciprocalCutWeight,
      reciprocalCutMonomial, reciprocalCutVar, reciprocalCutX, TermIsDefined, Expr.closed, exprValue,
      Function.update, ha] using ht
  · simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept, rubi01_02_03_03Rule056TwoBinomialPowersRewriting, reciprocalCutMul, reciprocalCutWeight,
      reciprocalCutMonomial, reciprocalCutVar, reciprocalCutX, exprValue, assignmentWithIntegrals, Function.update, ha]

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept_holds_complex :
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| zero_intercept_holds InterpretationLaws.complex

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept_holds_real : rubi01_02_03_03Rule056TwoBinomialPowersRewritingAtZeroIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| zero_intercept_holds InterpretationLaws.real

private def cutIntegerPart : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }

private noncomputable def cutPointEnv (s : String) : ℂ :=
  if s = "a" ∨ s = "e" then 0 else if s = "mn2" then -2 else if s = "p" then 1/4 else if s = "q" then 1/2 else 1

local macro "read_reciprocal_cut" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted, rubi01_02_03_03Rule056TwoBinomialPowersRewriting,
    cutPointEnv, cutIntegerPart, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, evalWithPowers, Expr.variesWith, Expr.varList, intValue?_eq_some_iff,
    Function.update, Complex.cpow_natCast, Complex.cpow_neg_one, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

private theorem not_int_quarter : ¬ ∃ j : ℤ, (1/4 : ℂ) = j := by
  rintro ⟨j, hj⟩
  have hr := congrArg Complex.re hj
  norm_num at hr
  have hh : (j : ℝ) * 4 = 1 := by linarith only [hr]
  have h : j * 4 = 1 := by exact_mod_cast hh
  omega

private theorem not_int_half : ¬ ∃ j : ℤ, (1/2 : ℂ) = j := by
  rintro ⟨j, hj⟩
  have hr := congrArg Complex.re hj
  norm_num at hr
  have hh : (j : ℝ) * 2 = 1 := by linarith only [hr]
  have h : j * 2 = 1 := by exact_mod_cast hh
  omega

private theorem reciprocal_cut_source :
    (CoverageReading.complex cutIntegerPart).SourceAt rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted cutPointEnv (-1) := by
  refine ⟨?_, ?_⟩
  · read_reciprocal_cut [not_int_half, not_int_quarter]
  · have hC : ContinuousAt (fun t : ℂ => (t^2)⁻¹) (-1) := by fun_prop (disch := norm_num)
    have hs : ∀ᶠ t in 𝓝 (-1 : ℂ), (t^2)⁻¹ ∈ Complex.slitPlane :=
      hC.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num : ((-1 : ℂ)^2)⁻¹ ∈ Complex.slitPlane))
    filter_upwards [hs, eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with t hS ht
    read_reciprocal_cut [ht, Complex.cpow_intCast, Complex.cpow_neg, hS, Complex.one_mem_slitPlane]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inr ⟨-2, by norm_num⟩⟩

/-- With `a=e=0, c=d=n=1, p=1/4, q=1/2`, the original nested fourth
root is defined near `x=-1`, but the written residual uses `x^(-1/2)` there. -/
theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.heads .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted) rfl
    cutPointEnv (-1) reciprocal_cut_source.1 reciprocal_cut_source.2 (rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.integrals.head!)
    (by simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted, rubi01_02_03_03Rule056TwoBinomialPowersRewriting]) ?_
    (h.2 cutIntegerPart (by simp [HeadInterpretation.Admits, rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.heads])).2.2
  read_reciprocal_cut [Complex.slitPlane]
  intro j hj
  exact (not_int_half ⟨-j, by push_cast; linear_combination -hj⟩).elim

abbrev reciprocalCutAdd := Expr.app2 .add
abbrev reciprocalPositiveOrder := reciprocalCutMul (.int 2) (reciprocalCutVar "n")
abbrev reciprocalOrderCondition : Condition := .eq (reciprocalCutVar "mn2")
  (reciprocalCutMul (.int (-2)) (reciprocalCutVar "n"))
abbrev reciprocalPositivePower := Expr.pow reciprocalCutX reciprocalPositiveOrder
abbrev reciprocalRationalBase := reciprocalCutMul
  (reciprocalCutAdd (reciprocalCutMul (reciprocalCutVar "a") reciprocalPositivePower) (reciprocalCutVar "c"))
  (.pow reciprocalPositivePower (.int (-1)))

/-- Clear the negative coordinate order inside the base, before taking
its principal power. No separate power of the numerator is needed. -/
def rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase : CalculusRule :=
  { rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted with
    id := rubi01_02_03_03Rule056TwoBinomialPowersRewriting.id ++ "ByNestedRationalBase"
    conditions := [reciprocalOrderCondition]
    result := .var "I1"
    integrals := [("I1", reciprocalCutMul reciprocalCutWeight (.pow reciprocalRationalBase (.var "p")))] }

private theorem nested_rational_holds {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase.conditions
      rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase.body rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase.result rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase.integrals := by
  refine L.reductionHolds_of_linear_combination rfl fun env hc t ht => ?_
  have hm : env "mn2" = (-2 : K) * env "n" := by
    simpa [rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase, reciprocalOrderCondition, reciprocalCutMul, reciprocalCutVar,
      AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  have hn : P.powDefined t (env "mn2") := by
    simpa [exprValue, Function.update] using ht.2.1.2.2.2.2
  have hpos := ((PowerEquals.self hn).zpow L (-1)).congr
    (b := (2 : K) * env "n") (by push_cast; linear_combination -hm)
  have hP : P.pow t (2 * env "n") ≠ 0 := hpos.2.symm ▸ hpos.ne_zero L
  have hprod : (env "a" * P.pow t (2 * env "n") + env "c") * (P.pow t (2 * env "n"))⁻¹ =
      env "a" + env "c" * P.pow t (env "mn2") := by
    rw [hpos.2, zpow_neg_one, inv_inv]
    have hn0 := (PowerEquals.self hn).ne_zero L
    field_simp
  have hb : P.powDefined (env "a" + env "c" * P.pow t (env "mn2")) (env "p") := by
    simpa [TermIsDefined, Expr.closed, exprValue, Function.update] using ht.2.2
  refine ⟨⟨?_, trivial⟩, trivial, ?_⟩
  · refine ⟨ht.1, ?_⟩
    simp [reciprocalRationalBase, reciprocalPositivePower, reciprocalPositiveOrder, reciprocalCutAdd,
      reciprocalCutMul, reciprocalCutX, reciprocalCutVar, TermIsDefined, Expr.closed, exprValue,
      Function.update, L.pow.pow_neg_one, hpos.1, hP, hprod, hb]
  · simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase, rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted, rubi01_02_03_03Rule056TwoBinomialPowersRewriting, reciprocalRationalBase, reciprocalPositivePower, reciprocalPositiveOrder,
      reciprocalCutAdd, reciprocalCutMul, reciprocalCutX, reciprocalCutVar, exprValue, assignmentWithIntegrals,
      Function.update, L.pow.pow_neg_one, hprod]

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase_holds_complex :
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| nested_rational_holds InterpretationLaws.complex

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted_covered_by_variants_complex :
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.CoveredByVariants rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.heads [rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase] .complex := by
  refine ⟨by simp, ?_, ⟨cutIntegerPart, cutPointEnv, -1, by simp [HeadInterpretation.Admits, rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted.heads], reciprocal_cut_source⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    refine ⟨rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase, by simp, ?_, h.2⟩
    intro cond hc
    apply h.1 cond
    simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingByNestedRationalBase] at hc
    subst cond
    simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingAsPrinted, rubi01_02_03_03Rule056TwoBinomialPowersRewriting, reciprocalOrderCondition, reciprocalCutVar, reciprocalCutMul]

end OSR.Rubi
