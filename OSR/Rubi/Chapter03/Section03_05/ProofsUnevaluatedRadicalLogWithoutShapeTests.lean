module

public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
import OSR.Toolkit.SubstitutionRule

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The residual integral has the same radicand, so its degree and shape do not matter. -/
def rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients : CalculusRule :=
  { rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated with
    id := "integration.rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients"
    conditions := []
    description := "Keep the radical logarithm in an unevaluated integral without shape tests" }

noncomputable def rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients.heads :
    List HeadSemantics := []

theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients.heads
      rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients.heads],
    fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients.heads
      rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients.heads],
    fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

/-- With the free weight `v(x) = x`, the original rules out the radicand `x²`. -/
theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients_instance :
    let env : String → ℝ := fun s => if s = "u0" ∨ s = "u1" ∨ s = "e" then 0 else 1
    let E := { FieldInterpretation.real.ext with fn := fun _ vs => vs.headD 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x : ℝ in 𝓝 (-1), DefinedWithPowers I P (Function.update env "x" x) r.body := by
  simp only [rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedAnyCoefficients,
    rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated]
  refine ⟨by simp, .of_forall fun x => ?_⟩
  norm_num [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Function.update, Real.rpow_natCast]
  exact ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), sq_nonneg x⟩, by positivity⟩

end OSR.Rubi
