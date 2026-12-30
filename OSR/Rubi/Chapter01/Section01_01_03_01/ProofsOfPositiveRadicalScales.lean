module

public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.PositiveRadicalNormalization
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-! # Preserve the sign of real radicands when normalizing their scale -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit
open OSR.Toolkit.PositiveRadicalNormalization Filter Topology

/-- The printed normalization with its original selectors. -/
def rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting with
    id := rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:23"
    conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
      .ge (.int 0) (.var "a"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }


def rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 2
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted, rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 2, 0 < -1 + v ^ 4 :=
      (show Continuous (fun v : ℝ => -1 + v ^ 4) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted, rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted, rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted.conditions "a" .squareRoot
    (.right (.int 1) (.reciprocal .hole))
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))))

def rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewritingAsPrinted]) (by decide) rfl

/-- The printed normalization with its original selectors. -/
def rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting with
    id := rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:35"
    excluded := []
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }


def rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted_not_holds_real : ¬ rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "b" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted, rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + -(v ^ 4) :=
      (show Continuous (fun v : ℝ => 2 + -(v ^ 4)) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted, rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    have hq : ∀ k : ℤ, (3 / 4 : ℝ) ≠ k := fun k h =>
      not_intCast_of_not_dvd (x := (3 / 4 : ℝ)) 3 4 (by norm_num) (by norm_num) ⟨k, h⟩
    real_defined [r, rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted, rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq, hq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted.conditions "b" (.fraction 3 4)
    (.right (.int 1) (.reciprocal .hole))
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))))

def rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingPositiveRadicalScale_holds_real : rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
