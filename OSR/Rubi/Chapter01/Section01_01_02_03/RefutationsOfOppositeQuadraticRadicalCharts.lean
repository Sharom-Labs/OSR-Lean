module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules008To052
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The complementary quadratic balance does not fix the radical chart

The elliptic primitive can send a regular real source neighborhood beyond
arcsine's domain. The related quotient rewrite can make the radical of
the normalized first binomial negative. These failures occupy open
source intervals and are not choices about values at isolated points.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace OppositeQuadraticRadicalCharts

abbrev b8 := rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm
abbrev v := Expr.var
abbrev z := Expr.int
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev balance : Condition := .eq (add (mul (v "b") (v "c")) (mul (v "a") (v "d"))) (z 0)

end OppositeQuadraticRadicalCharts

open OppositeQuadraticRadicalCharts

/-- The literal release selectors, without the positive-intercept guard. -/
def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten : CalculusRule :=
  { rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm with
    id := rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.id ++ "AsWritten", conditions := [balance, .gt (v "a") (z 0), .gt (v "d") (z 0)],
    offCutComplex := []}

noncomputable def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten.heads : List HeadSemantics := rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads

namespace OppositeQuadraticRadicalCharts

def sample8 (s : String) : ℝ := if s = "c" then -1 else if s = "a" then 1 else 2

local macro "sample_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  real_defined [$ts,*, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm, balance, v, z, mul, add,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, PowerExtension.real, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.args, Expr.closed, Function.update, intValue?_eq_some_iff, Real.rpow_neg_one,
    Real.rpow_natCast, Real.rpow_intCast] $[$l]?)

theorem written8_sample_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten sample8 1 := by
  constructor
  · simp only [CoverageReading.real]
    sample_defined [sample8]
  · simp only [CoverageReading.real]
    have hA : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1+2*t^2 := .of_forall fun _ => by positivity
    have hC : ∀ᶠ t : ℝ in 𝓝 1, 0 < -1+2*t^2 :=
      (show ContinuousAt (fun t : ℝ => -1+2*t^2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hA, hC] with t ha hc
    have hd : √(1+2*t^2) * √(-1+2*t^2) ≠ 0 := mul_ne_zero (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 hc).ne'
    sample_defined [sample8, ha.le, hc.le, hd]

/-- At `x=1`, the literal arcsine argument is `sqrt(4)/sqrt(1)=2`. -/
theorem arcsine_not_holds_real : ¬ rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten) rfl sample8 1 ?_ ?_ ?_ (h.2 E hE)
  · exact (written8_sample_source E).1
  · exact (written8_sample_source E).2
  · intro hG
    have hArg := hG.2.1.1.2
    have hsq : Real.sqrt (4 : ℝ) = 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num), Real.sqrt_nonneg (4 : ℝ)]
    sample_defined [sample8, hsq, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at hArg

abbrev root (x : Expr) := Expr.app2 .root x (z 2)
abbrev inv (x : Expr) := Expr.pow x (z (-1))
abbrev neg (x : Expr) := mul (z (-1)) x

end OppositeQuadraticRadicalCharts

open OppositeQuadraticRadicalCharts

/-- With `a=1`, `b=d=2` and `c=-1`, both source radicals are positive
near `x=1`, but the printed arcsine argument is `2`. -/
theorem rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten_not_holds_real :
    ¬ rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten.heads .real := arcsine_not_holds_real

end OSR.Rubi
