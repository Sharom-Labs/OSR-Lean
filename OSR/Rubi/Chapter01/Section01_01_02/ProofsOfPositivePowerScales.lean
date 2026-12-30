module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules008To040
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules022To059
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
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
def rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:41"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ge (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "b" then 2 else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hother, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting
    [.or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
      .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
      .ge (.int 0) (.var "a"),
      .ne (.var "c") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0)] "a" "p" (.right (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) .hole) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingPositivePowerScale_holds_real :
    rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

/-- The original expressions with the selectors from the written rule. -/
def rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting with
    id := rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:70"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.var "a"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)] }

def rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "b" then 2 else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hother, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting
    [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .nint (.var "p"),
      .ge (.int 0) (.var "a"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0)] "a" "p" (.left .hole (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))

theorem rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingPositivePowerScale_holds_real :
    rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

/-- The original expressions with the selectors from the written rule. -/
def rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting with
    id := rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:85"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 1),
    .nint (.var "p"),
    .ge (.int 0) (.var "a"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)] }

def rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "b" then 2 else if name = "m" then 2 else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hother, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingAsPrinted, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting
    [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.var "m") (.int (-1)),
      .ne (.var "m") (.int 1),
      .nint (.var "p"),
      .ge (.int 0) (.var "a"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0)] "a" "p" (.left (.right (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) .hole) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingPositivePowerScale_holds_real :
    rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

end OSR.Rubi
