module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The release conditions without the additional nonzero radicand constant. -/
def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted : CalculusRule :=
  let r := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction
  { r with
    id := r.id ++ "AsPrinted"
    conditions := [r.conditions[0]!, .ne (.var "c") (.int 0), .ne (.var "f") (.int 0)] }

noncomputable def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a=0`, `c=d=e=f=1` and `x=1`, the source is `log 3`; the denominator of
its written residual is `1 - 1 = 0`, despite the zero coefficient on its primitive. -/
private theorem log_zero_constant_residual_not_holds (result : Expr) :
    ¬ ({ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted with result }).HoldsForAllExponentsWithHeads
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.heads .real := by
  let r := { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted with result }
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let sample (s : String) : ℝ := if s = "a" then 0 else 1
  have hm := h.2 E hE
  have K := PowerDerivativeLaws.realWithHeads E
  change r.HoldsOnDomain _ _ _ _ r.body at hm
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample 1 ?_ ?_ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.integrals[0] (by simp
    [r, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction]) ?_ hm
  · real_defined [r, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, sample, K.pow_two]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    real_defined [r, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, sample, K.pow_two, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, Function.update, intValue?_eq_some_iff, show √(v ^ 2) = v from Real.sqrt_sq hv.le,
      show 0 < 1 + v + v by positivity, sq_nonneg v]
  · real_defined [r, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, sample, K.pow_two, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update]

/-- At the regular source point `x=1`, the printed residual divides by zero. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.heads .real :=
  log_zero_constant_residual_not_holds rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.result

/-- The list copy has the same printed conditions and residual. -/
def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted : CalculusRule :=
  let r := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy
  { r with
    id := r.id ++ "AsPrinted"
    conditions := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.conditions }

noncomputable def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.heads : List HeadSemantics := []

/-- The list copy has the same undefined residual at `x=1`. -/

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted_not_holds_real :
    ¬ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.HoldsForAllExponentsWithHeads
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.heads .real :=
  log_zero_constant_residual_not_holds rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.result

end OSR.Rubi
