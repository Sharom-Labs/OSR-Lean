module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.PositivePowerNormalization
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Real binomial normalizations with a positive scale -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit
  OSR.Toolkit.PositivePowerNormalization Filter Topology

private def witnessHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fnDefined := fun n _ => n = "k" }

private theorem zero_integer : ∃ z : ℤ, (0 : ℝ) = z := ⟨0, by norm_num⟩
private theorem one_integer : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by norm_num⟩
private theorem two_integer : ∃ z : ℤ, (2 : ℝ) = z := ⟨2, by norm_num⟩

private theorem half_not_integer : ¬ ∃ z : ℤ, (1/2 : ℝ) = z := by
  rintro ⟨z, hz⟩
  have h : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by rw [← hz]; norm_num)
  have k : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by rw [← hz]; norm_num)
  omega

private theorem half_ne_integer (z : ℤ) : (1/2 : ℝ) ≠ z := fun h => half_not_integer ⟨z, h⟩


/-- The original expressions with the selectors from the written rule. -/
def rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:52"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .nint (.var "m"),
    .ge (.int 0) (.var "d"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "c" then 2 else if name = "d" then -1 else if name = "e" then 2 else if name = "m" then (1/2) else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v := by nlinarith [sq_nonneg (v - 3 / 4)]
    have hQ : 0 < -1 + v + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hlin, hQ, one_integer, two_integer]
  · real_defined [r, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting
    [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .nint (.var "m"),
      .ge (.int 0) (.var "d"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] "d" "m" (.left .hole (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingPositivePowerScale_holds_real :
    rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

/-- The original expressions with the selectors from the written rule. -/
def rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:53"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .nint (.var "m"),
    .ge (.int 0) (.var "d"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "c" then 4 else if name = "d" then -1 else if name = "e" then 2 else if name = "m" then (1/2) else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v := by nlinarith [sq_nonneg (v - 3 / 4)]
    have hQ : 0 < -1 + 4 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hlin, hQ, one_integer, two_integer]
  · real_defined [r, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting
    [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .nint (.var "m"),
      .ge (.int 0) (.var "d"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] "d" "m" (.left .hole (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingPositivePowerScale_holds_real :
    rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

end OSR.Rubi
