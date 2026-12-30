module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedLocallyConstantFactor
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
def rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting with
    id := rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:80"
    conditions := [.ne (.var "f") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }


def rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "e" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < -v :=
      (show Continuous (fun v : ℝ => -v) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewriting rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted.conditions "e" .squareRoot
    (.right (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.reciprocal (.left .hole (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))
    (.app2 .mul (.var "e") (.var "x"))

def rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_08Rule042LinearOverProductOfSqrtXAndSqrtQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

/-- The printed normalization with its original selectors. -/
def rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting with
    id := rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:170"
    conditions := [.ge (.int 0) (.var "a"),
      .ne (.var "e") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }


def rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "b" then 4 else if k = "c" then -2 else if k = "d" then 1/2 else if k = "e" then 2 else if k = "a" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (show Continuous (fun v : ℝ => v) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    have e1 : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 4 * v ^ 2 :=
      (show Continuous (fun v : ℝ => -1 + 4 * v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    have e2 : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 - (1 / 2) * v :=
      (show Continuous (fun v : ℝ => 2 - (1 / 2) * v) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0, e1, e2] with v h0 h1 h2
    have hlin : (-2 : ℝ) + (1 / 2) * v ≠ 0 := by linarith [h2]
    real_defined [r, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h1, h2, h0.ne', h1.ne', h2.ne', hlin] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted.conditions "a" .squareRoot
    (.right (.int 1) (.reciprocal (.right (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) .hole)))
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))

def rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_08Rule108OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
