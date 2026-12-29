module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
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
def rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting with
    id := rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:36"
    conditions := [.gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
      .ge (.int 0) (.var "a"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }


def rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 2
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 2, 0 < -1 + v ^ 4 :=
      (show Continuous (fun v : ℝ => -1 + v ^ 4) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted.conditions "a" .squareRoot
    (.right (.int 1) (.reciprocal (.right (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) .hole)))
    (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))

def rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingAsPrinted]) (by decide) rfl

/-- The printed normalization with its original selectors. -/
def rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting with
    id := rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:27"
    conditions := [.gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ge (.int 0) (.var "a"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }


def rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "d" then 1/2 else if k = "e" then 2 else if k = "c" then 16 else if k = "a" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 16 * v ^ 4 :=
      (show Continuous (fun v : ℝ => -1 + 16 * v ^ 4) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted.conditions "a" .squareRoot
    (.right (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.reciprocal .hole))
    (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))

def rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
