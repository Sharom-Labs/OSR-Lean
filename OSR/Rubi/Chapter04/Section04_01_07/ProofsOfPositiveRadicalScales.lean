module

public import OSR.Rubi.Chapter04.Section04_01_07.StatedLocallyConstantFactor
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
def rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted : CalculusRule :=
  {rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting with
    id := rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:13"
    conditions := [.ge (.int 0) (.var "a"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "f") (.int 0)] }


def rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted_not_holds_real : ¬ rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads .real := by
  let r := rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then -1 else if k = "b" then 4 else if k = "e" then 0 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (Real.pi / 2)
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression, Toolkit.sumExpression, Toolkit.variableExpression, Toolkit.integerExpression, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 (Real.pi / 2), 0 < -1 + 4 * Real.sin v ^ 2 :=
      (show Continuous (fun v : ℝ => -1 + 4 * Real.sin v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression, Toolkit.sumExpression, Toolkit.variableExpression, Toolkit.integerExpression, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.rootExpression, Toolkit.sumExpression, Toolkit.variableExpression, Toolkit.integerExpression, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewriting rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted.conditions "a" .squareRoot
    (.right (.int 1) (.reciprocal .hole))
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))

def rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingPositiveRadicalScale_holds_real : rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi04_01_07Rule015OneOverSqrtOfQuadraticBinomialInSinRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
