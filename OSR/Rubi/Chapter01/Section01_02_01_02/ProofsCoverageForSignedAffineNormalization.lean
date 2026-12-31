module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.AffineMagnitudeReduction
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Affine normalization without a signed coefficient power -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample
open OSR.Toolkit.MagnitudePowerTransfer (add mul inv v)

/-- The release chooses a moving affine with nonpositive intercept and nonintegral order. -/
def rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.id ++ "AsWritten"
    conditions := [.eq (add (add (mul (v "c") (.pow (v "d") (.int 2)))
        (mul (mul (mul (.int (-1)) (v "b")) (v "d")) (v "e")))
        (mul (v "a") (.pow (v "e") (.int 2)))) (.int 0),
      .nint (v "m"), .ge (.int 0) (v "d"), .ne (v "d") (.int 0),
      .ne (v "e") (.int 0), .ne (v "b") (.int 0), .ne (v "c") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten.heads : List HeadSemantics := []

/-- Extract a positive magnitude rather than the signed intercept. -/
def rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes : CalculusRule :=
  { rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.id ++ "ByCoefficientMagnitudes"
    conditions := []
    result := mul (.pow (coefficientMagnitude "d" "e") (v "m")) (v "I1")
    integrals := [("I1", mul (.pow
      (mul (add (v "d") (mul (v "e") (v "x"))) (inv (coefficientMagnitude "d" "e"))) (v "m"))
      (.pow (add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (.int 2))))
        (.fn "p" (.args [v "x"]))))]
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes.heads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes .real := by
  refine ⟨by simp [rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact weighted_named_affine_magnitude_reduction_holds (InterpretationLaws.realWithHeads E)
    (AffineMagnitudeLaws.realWithHeads E) "d" "e" (v "x") _ (by decide) (by decide) (by decide) (by decide)

private def sampleReading : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun k _ => if k = "p" then 1 else 0, fnDefined := fun _ _ => True }

private noncomputable def sample (s : String) : ℝ :=
  if s = "m" then 1/2 else if s = "d" then -1 else if s = "b" then -2 else 1

private theorem half_not_int : ¬ ∃ n : ℤ, (1/2 : ℝ) = n :=
  fun ⟨n, hn⟩ => InterpretationLaws.not_exists_int_and_of_not_dvd (Q := fun _ => True)
    1 2 (by decide) (by norm_num) ⟨n, hn, trivial⟩

private theorem source_weights : ∀ᶠ t : ℝ in 𝓝 2, 0 < -1+t ∧ 0 < 1 + -(2*t) + t^2 :=
  ((show ContinuousAt (fun t : ℝ => -1+t) 2 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
  ((show ContinuousAt (fun t : ℝ => 1 + -(2*t) + t^2) 2 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

local macro "read_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten, rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting, sampleReading, sample, half_not_int,
    CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.real, PowerExtension.realWithHeads, intValue?_eq_some_iff, add, mul, v,
    Expr.args, DefinedArgumentsWithPowers, evalArgumentsWithPowers, List.head!, $ts,*])

/-- At `x = 2` the affine source base is positive but the corresponding normalized base is `-1`. -/
theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten.heads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten .real := by
  intro h
  let r := rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten
  apply not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample 2
    (i := r.integrals.head!) (hi := List.mem_cons_self ..) (I := FieldInterpretation.real.withHeadInterpretation sampleReading)
    (P := PowerExtension.realWithHeads sampleReading) ?_ ?_ ?_ (h.2 sampleReading (by simp [rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten.heads, HeadInterpretation.Admits]))
  · read_witness [r]
  · filter_upwards [source_weights] with t ⟨ha, hq⟩
    read_witness [r, ha, ha.ne', hq, hq.ne']
  · read_witness [r]

/-- The magnitude normalization covers all written real source neighborhoods. -/
theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingAsWritten [] [rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes] .real := by
  refine ⟨by simp, ?_, ⟨sampleReading, sample, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_witness []
  · filter_upwards [source_weights] with t ⟨ha, hq⟩
    read_witness [ha, ha.ne', hq, hq.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes, by simp, by simp [rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingByCoefficientMagnitudes], h.2⟩

end OSR.Rubi
