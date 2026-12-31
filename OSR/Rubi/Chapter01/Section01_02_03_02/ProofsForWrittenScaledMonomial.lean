module

public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
public import OSR.Toolkit.RealMonomialMagnitude
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegralScaledFactor
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # The written normalization of a real scaled monomial

The written source may use `d*x > 0` when both coordinates are negative.
Then `x^m` need not have a real value. Extract magnitudes for nonintegral
orders, and extract the signed scale for integer orders. Neither chart
changes the source or rewrites its remaining trinomial power.
-/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.RealMonomialMagnitude
open OSR.FractionalPower.RealCounterexample

abbrev realScaledMonomialTail := Expr.pow
  (add (add (v "a") (mul (v "b") (.pow x (v "mn")))) (mul (v "c") (.pow x (v "n")))) (v "p")

/-- Read the written coordinate relation and the integer split, without the extra scale tests. -/
def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted : CalculusRule :=
  { rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.id ++ "AsPrinted"
    conditions := rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.conditions.take 2 }

def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads : List HeadSemantics := []

/-- For nonintegral real order, extract magnitudes without testing the sign of the scale. -/
def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes : CalculusRule :=
  { rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.id ++ "ByRealMagnitudes"
    conditions := tests "m"
    result := result "d" "m"
    integrals := [("I1", mul (normalized "m") realScaledMonomialTail)]
    offCutComplex := [] }

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes_holds_real :
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| holds realScaledMonomialTail "d" "m" (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- For integer order, extract the signed scale without evaluating a fractional part. -/
def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower : CalculusRule :=
  { rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.id ++ "ByIntegerPower"
    conditions := [.int (v "m")]
    result := mul (.pow (v "d") (v "m")) (v "I1")
    integrals := [("I1", mul (.pow x (v "m")) realScaledMonomialTail)]
    offCutComplex := [] }

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower_holds_real :
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower.HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  obtain ⟨j, hj⟩ : ∃ j : ℤ, env "m" = j := by
    simpa [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  let ρ := Function.update env "x" t
  have hd : PowerExtension.real.powDefined (env "d" * t) (env "m") := by
    simpa [exprValue, Function.update] using ht.1.2.2
  have hd0 := left_ne_zero_of_mul (InterpretationLaws.real.pow.ne_zero _ _ hd)
  obtain ⟨_, hx, _⟩ := InterpretationLaws.real.integral_scaled_power
    (c := env "d") (v := t) rfl (hj ▸ hd)
  have hD := InterpretationLaws.real.pow.int_defined (env "d") j hd0
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨trivial, trivial, Or.inr ?_⟩, ht.2⟩, trivial⟩
    simpa [v, x, exprValue, Function.update, hj] using hx
  · simpa [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower, mul, v, TermIsDefined, Expr.closed, exprValue, assignmentWithIntegrals, hj] using hD
  · simp [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting, mul, v, x, Expr.closed, exprValue,
      assignmentWithIntegrals, Function.update, ρ, hj, Toolkit.real_pow_eq, Real.rpow_intCast, mul_zpow, mul_assoc]

private def splitAtHalf : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }

private def negativeScaleWitness (s : String) : ℝ :=
  if s = "d" ∨ s = "mn" then -1 else if s = "m" then 1/2 else if s = "b" ∨ s = "c" then 0 else 1

local macro "read_scaled_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting, negativeScaleWitness,
    splitAtHalf, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_one, Real.rpow_neg_one, intValue?_eq_some_iff])

private theorem negative_scale_source :
    (CoverageReading.real splitAtHalf).SourceAt rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted negativeScaleWitness (-1) := by
  refine ⟨?_, ?_⟩
  · norm_num [CoverageReading.real, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting, negativeScaleWitness,
      splitAtHalf, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    read_scaled_witness [ht, ht.ne]
    exact ⟨Or.inr ⟨-1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩

/-- At `d=x=-1` and `m=1/2` the original scaled power has a regular real
source. The written residual instead tries to take a square root of negative `x`. -/
theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads .real := by
  intro h
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted) rfl
    negativeScaleWitness (-1) negative_scale_source.1 negative_scale_source.2 (rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted.integrals.head!) (by simp [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting]) ?_
    (h.2 splitAtHalf (by simp [HeadInterpretation.Admits, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads]))
  have hn : ¬ ∃ j : ℤ, (1/2 : ℝ) = j := by
    rintro ⟨j, hj⟩
    have he : (j : ℝ) * 2 = 1 := by linarith only [hj]
    have h : j * 2 = 1 := by exact_mod_cast he
    omega
  norm_num [CoverageReading.real, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting, negativeScaleWitness,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, hn]

/-- Integral and nonintegral orders cover every real point of the written source. -/
theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted_covered_by_variants_real :
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingAsPrinted.CoveredByVariants [] [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes] .real := by
  refine ⟨by simp, ?_, ⟨splitAtHalf, negativeScaleWitness, -1, by simp [HeadInterpretation.Admits], negative_scale_source⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    by_cases hi : ∃ j : ℤ, env "m" = j
    · refine ⟨rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByIntegerPower, by simp, ?_, h.2⟩
      intro c hc
      have he : c = .int (v "m") := List.mem_singleton.1 hc
      subst c
      refine ⟨trivial, ?_⟩
      simpa [v, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hi
    · refine ⟨rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes, by simp, ?_, h.2⟩
      intro c hc
      have he : c = .nint (v "m") := List.mem_singleton.1 hc
      subst c
      refine ⟨trivial, ?_⟩
      simpa [v, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hi

end OSR.Rubi
