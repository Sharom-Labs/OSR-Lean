module

public import OSR.Toolkit.RealWrittenSquareFactor
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.WeightedIntegral

@[expose] public section

/-! Factor a real square without making a sign assumption on its linear factor. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

def absoluteSquareConditions : List Condition :=
  [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
   .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4))
     (.var "a")) (.var "c"))) (.int 0), .gt (.var "c") (.int 0)]

def absoluteSquareResidual (W : Expr) : Expr :=
  .app2 .mul W (.pow (.app1 .abs writtenSquareHalfFactor) (.app2 .mul (.int 2) (.var "p")))

/-- At positive normalization the square produces a power of the magnitude of the half-factor. -/
theorem real_absolute_square_reduction (E : HeadInterpretation ℝ) (W : Expr) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" absoluteSquareConditions (writtenSquareSource W)
      (.app2 .mul (writtenSquarePrefactor false) (.var "I1")) [("I1", absoluteSquareResidual W)] := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hcs x hF => ?_
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have hn : env "n2" = 2 * env "n" := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
      hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [absoluteSquareConditions])
  have hd : (env "b") ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hcs _ (by simp [absoluteSquareConditions] :
      .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4))
        (.var "a")) (.var "c"))) (.int 0) ∈ absoluteSquareConditions)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, L.pow.pow_two, I,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two] using h
  have hc : 0 < env "c" := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation] using
      hcs (.gt (.var "c") (.int 0)) (by simp [absoluteSquareConditions])
  have hs : RealPowerIsDefined x (env "n") := by
    simpa [DefinedWithPowers, evalWithPowers, Expr.closed, pow_defined_iff_real] using hF.2.1.1.2.2
  have h2 : x ^ (env "n2") = (x ^ (env "n")) ^ (2 : ℕ) := by
    rw [hn]
    simpa [realWithHeads_pow, mul_comm] using (L.alg.mul_int x (env "n") 2 hs).2
  let s : ℝ := env "b" * 2⁻¹ + env "c" * x ^ env "n"
  have he : env "a" + env "b" * x ^ env "n" + env "c" * x ^ env "n2" = s ^ 2 / env "c" := by
    rw [h2]
    dsimp [s]
    apply (eq_div_iff hc.ne').2
    ring_nf at hd ⊢
    linarith
  have hpow : RealPowerIsDefined (s ^ 2 / env "c") (env "p") := by
    rw [← he]
    simpa [writtenSquareSource, DefinedWithPowers, evalWithPowers, Expr.closed, realWithHeads_pow, pow_defined_iff_real] using hF.2.2.2
  have hmag : 0 < |s| := abs_pos.mpr fun h => base_ne_zero_of_pow_defined hpow (by simp [h])
  have hC : RealPowerIsDefined (env "c") (env "p") := .inl hc
  have hS : RealPowerIsDefined |s| (2 * env "p") := .inl hmag
  have H : (s ^ 2 / env "c") ^ env "p" = |s| ^ (2 * env "p") / env "c" ^ env "p" := by
    rw [Real.div_rpow (sq_nonneg _) hc.le, ← sq_abs s, ← Real.rpow_natCast_mul (abs_nonneg s)]
    norm_num
  have hW := hF.1
  have hAbs : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs s := trivial
  have eAbs : (FieldInterpretation.real.withHeadInterpretation E).fn .abs s = |s| := rfl
  simp [writtenSquarePrefactor, absoluteSquareResidual, writtenSquareHalfFactor, writtenSquareSource,
    DefinedWithPowers, evalWithPowers, L.pow.pow_neg_one, Expr.closed, realWithHeads_pow, pow_defined_iff_real,
    hW, hs, hC, hC.pow_ne, hS, show env "b" * 2⁻¹ + env "c" * x ^ env "n" = s from rfl, he,
    hAbs, eAbs]
  exact ⟨by rw [H, div_eq_mul_inv]; ring, hasDerivAt_const _ _⟩

end OSR.Toolkit
