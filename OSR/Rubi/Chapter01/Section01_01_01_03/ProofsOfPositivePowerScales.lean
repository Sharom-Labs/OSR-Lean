module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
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
def rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting with
    id := rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:75"
    conditions := [.int (.fn "k" (.args [(.var "n")])),
    .nint (.var "m"),
    .nint (.var "n"),
    .ge (.int 0) (.var "c"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "d" then 2 else if name = "m" then (1/2) else if name = "n" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting
    [.nint (.var "m"),
      .nint (.var "n"),
      .ge (.int 0) (.var "c"),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] "c" "n" (.left (.right (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) .hole) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingPositivePowerScale_holds_real :
    rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

/-- The original expressions with the selectors from the written rule. -/
def rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting with
    id := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:63"
    conditions := [.int (.fn "k" (.args [(.var "n")])),
    .nint (.var "m"),
    .nint (.var "n"),
    .ge (.int 0) (.var "c"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "d" then 2 else if name = "m" then (1/2) else if name = "n" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting
    [.nint (.var "m"),
      .nint (.var "n"),
      .ge (.int 0) (.var "c"),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] "c" "n" (.left (.right (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) .hole) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingPositivePowerScale_holds_real :
    rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl


end OSR.Rubi
