module

public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedLocallyConstantFactor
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
def rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting with
    id := rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18"
    conditions := [.ge (.int 0) (.var "c"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }


def rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "d" then 4 else if k = "e" then 2 else if k = "f" then 2 else if k = "c" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 4 * v ^ 2 :=
      (show Continuous (fun v : ℝ => -1 + 4 * v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0] with v h0
    real_defined [r, rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h0.ne'] <;>
      (repeat' apply And.intro) <;>
      try nlinarith
    right; left
    apply mul_pos
    · exact mul_pos (by nlinarith [sq_nonneg v]) (Real.sqrt_pos.2 h0)
    · exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg v])
  ·
    real_defined [r, rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewriting rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted.conditions "c" .squareRoot
    (.right (.int 1) (.reciprocal (.left (.right (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) .hole) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)))))
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))

def rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_05Rule018OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
