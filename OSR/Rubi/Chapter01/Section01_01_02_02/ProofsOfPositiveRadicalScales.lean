module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedLocallyConstantFactor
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
def rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting with
    id := rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:42"
    conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
      .ne (.var "c") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }


def rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "c" then 2 else if k = "b" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (show Continuous (fun v : ℝ => v) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    have e1 : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + -(v ^ 2) :=
      (show Continuous (fun v : ℝ => 2 + -(v ^ 2)) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0, e1] with v h0 h1
    have hv2 : 0 < 2 * v := by positivity
    real_defined [r, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h1, h0.ne', h1.ne', hv2] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    have hq : ∀ k : ℤ, (1 / 4 : ℝ) ≠ k := fun k h =>
      not_intCast_of_not_dvd (x := (1 / 4 : ℝ)) 1 4 (by norm_num) (by norm_num) ⟨k, h⟩
    real_defined [r, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq, hq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewriting rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted.conditions "b" (.fraction 1 4)
    (.right (.int 1) (.reciprocal (.right (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) .hole)))
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))

def rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_02Rule019OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

/-- The printed normalization with its original selectors. -/
def rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting with
    id := rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:45"
    conditions := [.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }


def rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual has a negative radicand at a regular source point. -/
theorem rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "b" then -1 else if k = "c" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_ hnone
  · real_defined [r, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four]
  ·
    have e0 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < -v :=
      (show Continuous (fun v : ℝ => -v) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    have e1 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 2 + -(v ^ 2) :=
      (show Continuous (fun v : ℝ => 2 + -(v ^ 2)) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [e0, e1] with v h0 h1
    have hs : 0 ≤ (-v : ℝ) := h0.le
    real_defined [r, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, real_root_two_eq, Real.sqrt_ne_zero',
      h0, h1, h0.ne', h1.ne'] <;>
      (repeat' apply And.intro) <;>
      first | positivity | nlinarith | (left; first | positivity | nlinarith) | (right; left; positivity)
  ·
    real_defined [r, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, real_pow_four, List.head!, Real.sin_pi_div_two, FieldInterpretation.toInt?_eq]

/-- Divide the radicand by a positive magnitude instead of changing its sign. -/
def rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingPositiveRadicalScale : CalculusRule :=
  normalized rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewriting rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted.conditions "c" .squareRoot
    (.left .hole (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
    (.app2 .mul (.var "c") (.var "x"))

def rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingPositiveRadicalScale_holds_real : rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingPositiveRadicalScale.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingPositiveRadicalScale.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) <|
    normalized_holds_real (by decide) (by decide) (by simp [rubi01_01_02_02Rule022SqrtXOverSqrtQuadraticBinomialRewritingAsPrinted]) (by decide) rfl

end OSR.Rubi
