module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedLocallyConstantFactor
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
def rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted : CalculusRule :=
  {rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting with
    id := rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:79"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }


def rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted_not_holds_real : ¬ rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted.heads .real := by
  let r := rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "e" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < -v :=
      (show Continuous (fun v : ℝ => -v) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    have e1 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 1 + v + v ^ 2 :=
      (show Continuous (fun v : ℝ => 1 + v + v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0, e1] with v h0 h1
    real_defined [r, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h1, h0.ne', h1.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted, rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewriting rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted.conditions "e" .squareRoot
    (.right (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.reciprocal (.left .hole (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))
    (.app2 .mul (.var "e") (.var "x"))

def rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingPositiveRadicalScale_holds_real : rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_02_01_03Version4_16Rule079LinearOverProductOfSqrtXAndSqrtQuadraticRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
