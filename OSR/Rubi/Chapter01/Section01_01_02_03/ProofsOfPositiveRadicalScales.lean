module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.PositiveRadicalNormalization
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-! # Preserve the sign of real radicands when normalizing their scale -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit
open OSR.Toolkit.PositiveRadicalNormalization Filter Topology

/-- The printed normalization with its original selectors. -/
def rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting with
    id := rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:43"
    conditions := [.ge (.int 0) (.var "c"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }


def rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "b" then 1/2 else if k = "d" then 4 else if k = "c" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 4 * v ^ 2 :=
      (show Continuous (fun v : ℝ => -1 + 4 * v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewriting rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.conditions "c" .squareRoot
    (.right (.int 1) (.reciprocal (.right (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) .hole)))
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))

def rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_03Rule047OneOverTwoSqrtsOfQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

/-- The printed normalization with its original selectors. -/
def rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
    id := rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:48"
    conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))),
      .gt (.var "c") (.int 0),
      .ge (.int 0) (.var "a"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0)] }


def rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "b" then 3 else if k = "c" then 3 else if k = "d" then -1/2 else if k = "a" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 3 * v ^ 2 :=
      (show Continuous (fun v : ℝ => -1 + 3 * v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    have e1 : ∀ᶠ v : ℝ in 𝓝 1, 0 < 3 + -(1 / 2 * v ^ 2) :=
      (show Continuous (fun v : ℝ => 3 + -(1 / 2 * v ^ 2)) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0, e1] with v h0 h1
    real_defined [r, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h1, h0.ne', h1.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.conditions "a" .squareRoot
    (.left .hole (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))

def rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_03Rule054SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
