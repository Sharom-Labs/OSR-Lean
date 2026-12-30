module

public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedLocallyConstantFactor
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
def rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting with
    id := rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:124"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
      .ge (.int 0) (.var "a"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }


def rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "c" then 9 else if k = "a" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (show Continuous (fun v : ℝ => v) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    have e1 : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 9 * v ^ 2 :=
      (show Continuous (fun v : ℝ => -1 + 9 * v ^ 2) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0, e1] with v h0 h1
    real_defined [r, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h1, h0.ne', h1.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    have hq : ∀ k : ℤ, (1 / 3 : ℝ) ≠ k := fun k h =>
      not_intCast_of_not_dvd (x := (1 / 3 : ℝ)) 1 3 (by norm_num) (by norm_num) ⟨k, h⟩
    real_defined [r, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq, hq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted.conditions "a" (.fraction 1 3)
    (.right (.int 1) (.reciprocal (.right (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) .hole)))
    (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))

def rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
