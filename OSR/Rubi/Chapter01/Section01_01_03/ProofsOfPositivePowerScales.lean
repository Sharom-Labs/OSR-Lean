module

public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules003To057AndUnreleasedRule066AndVersion4_16Rules007To011
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules004To067
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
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
def rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_01_03_01Rule045BinomialPowerRewriting with
    id := rubi01_01_03_01Rule045BinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:43"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
    .nint (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .or (.nint (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p"))) (.ge (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 0)),
    .nint (.var "p"),
    .ge (.int 0) (.var "a"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "b" then 2 else if name = "n" then 2 else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted, rubi01_01_03_01Rule045BinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted, rubi01_01_03_01Rule045BinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted, rubi01_01_03_01Rule045BinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hother, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_03_01Rule045BinomialPowerRewritingAsPrinted, rubi01_01_03_01Rule045BinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_03_01Rule045BinomialPowerRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_03_01Rule045BinomialPowerRewriting
    [.or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
      .nint (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
      .or (.nint (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p"))) (.ge (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 0)),
      .nint (.var "p"),
      .ge (.int 0) (.var "a"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "p") (.int 0)] "a" "p" .hole (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))

theorem rubi01_01_03_01Rule045BinomialPowerRewritingPositivePowerScale_holds_real :
    rubi01_01_03_01Rule045BinomialPowerRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

/-- The original expressions with the selectors from the written rule. -/
def rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting with
    id := rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:81"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ge (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "b" then 2 else if name = "n" then 2 else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hother, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting
    [.or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
      .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
      .ge (.int 0) (.var "a"),
      .ne (.var "c") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "p") (.int 0)] "a" "p" (.right (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) .hole) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingPositivePowerScale_holds_real :
    rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

/-- The original expressions with the selectors from the written rule. -/
def rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_01_03_03Rule067TwoBinomialPowersRewriting with
    id := rubi01_01_03_03Rule067TwoBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:52"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .nint (.var "p"),
    .ge (.int 0) (.var "a"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)] }

def rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "b" then 2 else if name = "n" then 2 else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted, rubi01_01_03_03Rule067TwoBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted, rubi01_01_03_03Rule067TwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted, rubi01_01_03_03Rule067TwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hother, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_03_03Rule067TwoBinomialPowersRewritingAsPrinted, rubi01_01_03_03Rule067TwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_03_03Rule067TwoBinomialPowersRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_03_03Rule067TwoBinomialPowersRewriting
    [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.var "n") (.int (-1)),
      .nint (.var "p"),
      .ge (.int 0) (.var "a"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0)] "a" "p" (.left .hole (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))

theorem rubi01_01_03_03Rule067TwoBinomialPowersRewritingPositivePowerScale_holds_real :
    rubi01_01_03_03Rule067TwoBinomialPowersRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

/-- The original expressions with the selectors from the written rule. -/
def rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:66"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .nint (.var "p"),
    .ge (.int 0) (.var "a"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)] }

def rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 1` the powered binomial has base `1`, but its written normalized
base is `-1` and its exponent is `1/2`. -/
theorem rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "a" then -1 else if name = "b" then 2 else if name = "m" then 2 else if name = "n" then 2 else if name = "p" then (1/2) else 1
  intro h
  have hh := h.2 witnessHeads (by simp [rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      witnessHeads, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      half_not_integer, half_ne_integer, zero_integer, FieldInterpretation.real, Expr.closed]
  · filter_upwards [lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)] with v hv
    have hv0 : 0 < v := by linarith
    have hlin : 0 < 1 + v := by linarith
    have hother : 0 < 1 + v ^ 2 := by positivity
    have hB : 0 < -1 + 2 * v ^ 2 := by nlinarith [sq_nonneg (v - 3 / 4)]
    real_defined [r, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, hv0, hB, hother, hlin, one_integer, two_integer]
  · real_defined [r, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Function.update, Expr.closed, half_not_integer, half_ne_integer, one_integer, two_integer]

/-- The scale is positive even when the written intercept is negative. -/
def rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingPositivePowerScale : CalculusRule :=
  normalized rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting
    [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.var "m") (.int (-1)),
      .ne (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
      .nint (.var "p"),
      .ge (.int 0) (.var "a"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0)] "a" "p" (.left (.right (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) .hole) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))

theorem rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingPositivePowerScale_holds_real :
    rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewritingPositivePowerScale.HoldsForAllExponents .real :=
  normalized_holds_real (by decide) (by decide) (by decide) (by simp) rfl

end OSR.Rubi
