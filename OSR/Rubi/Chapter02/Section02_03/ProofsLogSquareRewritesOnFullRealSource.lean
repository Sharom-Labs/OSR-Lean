module

public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_03.ProofsRules059To091AndUnreleasedRule107OfExpOfSquareOfLinearInLogOfLinearPowerByRewriting
import OSR.Toolkit.AssumedExpansions
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.heads : List HeadSemantics := []

def rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.heads : List HeadSemantics := []

def rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.heads : List HeadSemantics := []

def rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.heads : List HeadSemantics := []

abbrev logSquareUnweightedSource := rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting
abbrev logSquareWeightedSource := rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting
def logSquareStationaryZero (s : String) : Condition := .eq (.var s) (.int 0)
def logSquareStationaryCondition : Condition :=
  .or (logSquareStationaryZero "e") (.or (logSquareStationaryZero "n") (.or (logSquareStationaryZero "b")
    (.or (logSquareStationaryZero "f") (.eq (.var "F") (.int 1)))))

def logSquareAffineWeight : Expr :=
  .pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")

private theorem log_square_stationary_constant (env : String → ℝ)
    (hs : env "e" = 0 ∨ env "n" = 0 ∨ env "b" = 0 ∨ env "f" = 0 ∨ env "F" = 1) (x t : ℝ) :
    evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x) logSquareUnweightedSource.body =
      evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t) logSquareUnweightedSource.body := by
  have hpow (v : ℝ) : PowerExtension.real.pow v 0 = 1 := by
    simpa using PowerDerivativeLaws.real.pow_int v 0
  rcases hs with he | hn | hb | hf | hF
  all_goals
    simp [logSquareUnweightedSource, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting,
      evalWithPowers, Function.update, hpow, *, PowerExtension.real, Real.one_rpow]

/-- When the squared-log exponential is stationary, integrate by multiplying
its unchanged expression by `x`. This does not ask for a logarithm of the
constant exponential base. -/
def rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue : CalculusRule :=
  { logSquareUnweightedSource with
    id := logSquareUnweightedSource.id ++ "AtStationaryValue"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:74"
    shape := .antideriv
    conditions := [logSquareStationaryCondition], offCutComplex := [], integrals := []
    result := .app2 .mul (.var "x") logSquareUnweightedSource.body }

theorem rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue_holds_real :
    rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue.HoldsForAllExponents .real := by
  change rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue.HoldsOnDomain
    FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) _
  apply holds_constant_body_primitive rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    apply log_square_stationary_constant env _ v t
    simpa [logSquareStationaryCondition, logSquareStationaryZero, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
      hc logSquareStationaryCondition (by simp [rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue])
  · intro env v
    change Function.update env "x" v "x" * _ = v * _
    simp only [Function.update_self, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue]

/-- With the affine weight present, the same stationary exponential is
pulled out of the integral without moving any sign across a power. -/
def rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue : CalculusRule :=
  { logSquareWeightedSource with
    id := logSquareWeightedSource.id ++ "AtStationaryValue"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:76"
    conditions := [logSquareStationaryCondition], offCutComplex := []
    result := .app2 .mul logSquareUnweightedSource.body (.var "I1")
    integrals := [("I1", logSquareAffineWeight)] }

theorem rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue_holds_real :
    rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  have hc' := (L.conditionHoldsWithPowers_iff_conditionHolds env logSquareStationaryCondition).2 hc.1
  have hs : env "e" = 0 ∨ env "n" = 0 ∨ env "b" = 0 ∨ env "f" = 0 ∨ env "F" = 1 := by
    simpa [logSquareStationaryCondition, logSquareStationaryZero, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc'
  have hT : TermIsDefined FieldInterpretation.real PowerExtension.real (Function.update env "x" t) logSquareAffineWeight ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real (Function.update env "x" t) logSquareUnweightedSource.body := ht.self_of_nhds
  refine ⟨⟨hT.1, trivial⟩, hT.2, ?_, ?_⟩
  · let ev := fun v => exprValue FieldInterpretation.real PowerExtension.real (Function.update env "x" v) logSquareUnweightedSource.body
    refine (hasDerivAt_const t (ev t)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    change ev v = ev t
    rw [show ev v = evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) logSquareUnweightedSource.body from
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.symm,
      show ev t = evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t) logSquareUnweightedSource.body from
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.symm]
    exact log_square_stationary_constant env hs v t
  · exact mul_comm _ _

def logSquareLiveConditions : List Condition :=
  [.ne (.var "e") (.int 0), .ne (.var "n") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0)]
def logSquarePositiveArgument : Expr :=
  .app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))

def logSquarePositiveArgumentSplit : Expr :=
  .app2 .mul
    (.pow logSquarePositiveArgument
      (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))))
    (.pow (.var "F")
      (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f"))
        (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
          (.pow (.app1 .ln logSquarePositiveArgument) (.int 2)))))

/-- Keep the mixed factor on the real logarithm's positive argument. Moving
it onto a possibly negative affine base is what caused the extra signed
power guard. -/
def rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument : CalculusRule :=
  { logSquareUnweightedSource with
    id := logSquareUnweightedSource.id ++ "OnPositiveArgument"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:74"
    conditions := logSquareLiveConditions, offCutComplex := []
    result := .var "I1", integrals := [("I1", logSquarePositiveArgumentSplit)] }

/-- Keep the written affine weight separate as well; its power is already
admitted by the original source. -/
def rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument : CalculusRule :=
  { logSquareWeightedSource with
    id := logSquareWeightedSource.id ++ "OnPositiveArgument"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:76"
    conditions := logSquareLiveConditions, offCutComplex := []
    result := .var "I1", integrals := [("I1", .app2 .mul logSquareAffineWeight logSquarePositiveArgumentSplit)] }

private theorem log_square_positive_argument_split_agrees (E : HeadInterpretation ℝ)
    (env : String → ℝ) (t : ℝ)
    (hc : ∀ c ∈ logSquareLiveConditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) logSquareUnweightedSource.body) :
    ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) logSquarePositiveArgumentSplit ∧
      evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" v) logSquarePositiveArgumentSplit =
      evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" v) logSquareUnweightedSource.body := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  let C := TrigAndExpLaws.realWithHeads E
  let B := ExponentialBaseLaws.real E
  have hc' : env "e" ≠ 0 ∧ env "n" ≠ 0 ∧ env "b" ≠ 0 ∧ env "f" ≠ 0 := by
    simpa [logSquareLiveConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  obtain ⟨he, hn, hb, hf⟩ := hc'
  let u := fun x : ℝ => env "d" + env "e" * x
  let z := fun x : ℝ => env "c" * P.pow (u x) (env "n")
  let p := fun x : ℝ => env "a" + env "b" * I.ln (z x)
  have hint : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hS : ∀ᶠ v in 𝓝 t, P.powDefined (u v) (env "n") ∧ 0 < z v ∧
      P.powDefined (env "F") (env "f" * p v ^ 2) := by
    simpa [logSquareUnweightedSource, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting,
      I, P, u, z, p, DefinedWithPowers, evalWithPowers, Function.update, Expr.closed,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, hint, and_assoc, -eventually_and] using hF
  have hZ : ∀ᶠ v in 𝓝 t, P.powDefined (u v) (env "n") ∧ HasDifferentiableLogarithmAt I P (z v) ∧
      P.powDefined (env "F") (env "f" * p v ^ 2) := hS.mono fun _ h =>
    ⟨h.1, HasDifferentiableLogarithmAt.real h.2.1, h.2.2⟩
  have hbase : IsExponentialBase I P (env "F") := by
    refine Section02_03.isExponentialBase_of_pow_sq_exponent_defined B hf
      (g := p) (g' := fun v => env "b" * (env "n" * env "e" / u v)) ?_ (hZ.mono fun _ h => h.2.2)
    filter_upwards [hZ] with v hv
    refine ⟨((hasStrictDerivAt_ln_const_mul_linear_pow K C hv.1 hv.2.1).hasDerivAt.const_mul _).const_add _, ?_⟩
    exact mul_ne_zero hb (div_ne_zero (mul_ne_zero hn he) (K.ne_zero _ _ hv.1))
  have hFpos : 0 < env "F" := hbase.1
  have hsplit := Section02_03.exponential_square_of_log_split K C B he hn hZ
  filter_upwards [hS, hsplit] with v hs ht
  simp [logSquarePositiveArgumentSplit, logSquarePositiveArgument, logSquareUnweightedSource,
    rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting, DefinedWithPowers,
    evalWithPowers, Function.update, Expr.closed, I, P, u, z, p, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, K.pow_two, hs.1, hs.2.1, hFpos, hint,
    ht.1, ht.2.1]
  exact ⟨⟨ht.2.1, ht.1⟩, ht.2.2.symm⟩

theorem rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument_holds_real :
    rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.HoldsForAllExponentsWithHeads
      rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.heads], fun E _ => ?_⟩
  exact reductionHoldsForAllExponents_of_eventually_same_value (by decide) (fun env hc t hF => log_square_positive_argument_split_agrees E env t hc hF)

theorem rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument_holds_real :
    rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.HoldsForAllExponentsWithHeads
      rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hF => ?_
  have hw : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) logSquareAffineWeight ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" v) logSquareUnweightedSource.body := hF
  filter_upwards [hw, log_square_positive_argument_split_agrees E env t hc (hw.mono fun _ h => h.2)] with v hv hs
  exact ⟨⟨hv.1, hs.1⟩, congrArg (_ * ·) hs.2⟩

private abbrev logSquareWeight : Expr :=
  .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
abbrev logSquareScale : Expr := .app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")
abbrev logSquareExponent : Expr := .app2 .mul logSquareScale (.app1 .ln (.var "F"))
private abbrev logSquareDenominatorOrder : Expr := .app2 .mul (.app2 .mul logSquareScale (.var "n")) (.app1 .ln (.var "F"))
private abbrev logSquareWeightedOrder : Expr := .app2 .add (.var "m") logSquareDenominatorOrder

private def logSquareNegativeSample (s : String) : ℝ :=
  if s = "F" then Real.exp (1 / 8) else if s = "d" ∨ s = "g" then -1 else if s = "n" then 2 else 1

private theorem log_square_odd_over_two_not_int (i k : ℤ) : ((2 * i + 1 : ℤ) : ℝ) / 2 ≠ (k : ℝ) := by
  intro h
  have h' : (2 : ℝ) * (k : ℝ) = ((2 * i + 1 : ℤ) : ℝ) := by rw [← h]; ring
  have h'' : (2 : ℤ) * k = 2 * i + 1 := by exact_mod_cast h'
  omega

private theorem log_square_quarter_not_int (k : ℤ) : (1 / 4 : ℝ) ≠ (k : ℝ) := by
  intro h
  have h' : (4 : ℝ) * (k : ℝ) = 1 := by rw [← h]; norm_num
  have h'' : (4 : ℤ) * k = 1 := by exact_mod_cast h'
  omega

private theorem log_square_half_not_int (k : ℤ) : (1 / 2 : ℝ) ≠ (k : ℝ) := by
  simpa using log_square_odd_over_two_not_int 0 k

private theorem log_square_three_halves_not_int (k : ℤ) : (3 / 2 : ℝ) ≠ (k : ℝ) := by
  simpa using log_square_odd_over_two_not_int 1 k

local macro "read_log_square" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, logSquareNegativeSample, logSquareWeight, logSquareScale,
    logSquareExponent, logSquareDenominatorOrder, logSquareWeightedOrder, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, Expr.closed, Real.log_exp, Real.exp_pos, Real.rpow_two,
    intValue?_eq_some_iff, log_square_quarter_not_int, log_square_half_not_int, log_square_three_halves_not_int])

/-- Keep the release scalar selector and the literal residual. -/
def rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted : CalculusRule :=
  { rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting with
    id := rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:74"
    conditions := [.nint logSquareExponent] }

/-- At `d=g=-1`, `n=2`, `F=exp(1/8)`, other coefficients one and `x=0`,
the source log is regular but the residual uses a nonintegral power of `-1`. -/
theorem rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted
  have H := h.2 E hE
  change r.HoldsOnDomain _ _ _ _ r.body at H
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl logSquareNegativeSample (0 : ℝ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting]) ?_ H
  · intro c hc
    change c ∈ [.nint logSquareExponent] at hc
    obtain rfl : c = .nint logSquareExponent := List.mem_singleton.1 hc
    read_log_square [rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting]
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hn : (-1 + x : ℝ) ≠ 0 := by linarith [show x < 1 from hx]
    have hp : 0 < (-1 + x : ℝ) ^ (2 : ℕ) := sq_pos_of_ne_zero hn
    have h1 : ∃ k : ℤ, (1 : ℝ) = (k : ℝ) := ⟨1, by norm_num⟩
    have h2 : ∃ k : ℤ, (2 : ℝ) = (k : ℝ) := ⟨2, by norm_num⟩
    read_log_square [r, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting, hn, hp, h1, h2]
  · read_log_square [r, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting]

/-- Keep the release scalar selector and the literal residual. -/
def rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted : CalculusRule :=
  { rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting with
    id := rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:76"
    conditions := [rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.conditions[0]] }

/-- At `d=g=-1`, `n=2`, `F=exp(1/8)`, other coefficients one and `x=0`,
the source log is regular but the residual uses a nonintegral power of `-1`. -/
theorem rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted
  have H := h.2 E hE
  change r.HoldsOnDomain _ _ _ _ r.body at H
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl logSquareNegativeSample (0 : ℝ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting]) ?_ H
  · intro c hc
    change c ∈ [rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.conditions[0]] at hc
    obtain rfl : c = rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.conditions[0] := List.mem_singleton.1 hc
    read_log_square [rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting]
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hn : (-1 + x : ℝ) ≠ 0 := by linarith [show x < 1 from hx]
    have hp : 0 < (-1 + x : ℝ) ^ (2 : ℕ) := sq_pos_of_ne_zero hn
    have h1 : ∃ k : ℤ, (1 : ℝ) = (k : ℝ) := ⟨1, by norm_num⟩
    have h2 : ∃ k : ℤ, (2 : ℝ) = (k : ℝ) := ⟨2, by norm_num⟩
    read_log_square [r, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, hn, hp, h1, h2]
  · read_log_square [r, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting]

private theorem log_square_real_cases_cover (E : HeadInterpretation ℝ)
    (r stationary live : CalculusRule)
    (hs : stationary.conditions = [logSquareStationaryCondition])
    (hl : live.conditions = logSquareLiveConditions)
    (hdomS : stationary.x = r.x ∧ stationary.body = r.body ∧ stationary.offCutReal = [] ∧ stationary.excluded = [])
    (hdomL : live.x = r.x ∧ live.body = r.body ∧ live.offCutReal = [] ∧ live.excluded = []) :
    (CoverageReading.real E).CoversAt r [stationary, live] := by
  intro env t h
  by_cases hzero : env "e" = 0 ∨ env "n" = 0 ∨ env "b" = 0 ∨ env "f" = 0 ∨ env "F" = 1
  · refine ⟨stationary, List.mem_cons_self, ?_, ?_⟩
    · simp [hs, logSquareStationaryCondition, logSquareStationaryZero, CoverageReading.real,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hzero]
    · simpa [CoverageReading.real, undefinedAtZerosOf, undefinedOnBranchCutsOf, hdomS.1, hdomS.2.1, hdomS.2.2.1, hdomS.2.2.2] using h.2
  · push Not at hzero
    refine ⟨live, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
    · simp [hl, logSquareLiveConditions, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2.1]
    · simpa [CoverageReading.real, undefinedAtZerosOf, undefinedOnBranchCutsOf, hdomL.1, hdomL.2.1, hdomL.2.2.1, hdomL.2.2.2] using h.2

/-- The live positive-argument split and stationary primitive cover every
real source neighborhood of the release selector. -/
theorem rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted_covered_by_variants_real :
    rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.CoveredByVariants []
      [rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue,
       rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument] .real := by
  refine ⟨by simp, by decide, ?_, fun E _ => log_square_real_cases_cover E _ _ _ rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real [] (by simp [AllHeadsHaveMeaning])
  refine ⟨E, logSquareNegativeSample, 0, hE, ?_, ?_⟩
  · intro c hc
    change c ∈ [.nint logSquareExponent] at hc
    obtain rfl : c = .nint logSquareExponent := List.mem_singleton.1 hc
    read_log_square [CoverageReading.real]
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hn : (-1 + x : ℝ) ≠ 0 := by linarith [show x < 1 from hx]
    have hp := sq_pos_of_ne_zero hn
    have h2 : ∃ k : ℤ, (2 : ℝ) = (k : ℝ) := ⟨2, by norm_num⟩
    read_log_square [CoverageReading.real, rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted,
      rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewriting, hn, hp, h2]

/-- The two weighted alternatives likewise cover all real source points,
without imposing a new condition on the affine weight. -/
theorem rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted_covered_by_variants_real :
    rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted.CoveredByVariants []
      [rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAtStationaryValue,
       rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingOnPositiveArgument] .real := by
  refine ⟨by simp, by decide, ?_, fun E _ => log_square_real_cases_cover E _ _ _ rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real [] (by simp [AllHeadsHaveMeaning])
  refine ⟨E, logSquareNegativeSample, 0, hE, ?_, ?_⟩
  · intro c hc
    change c ∈ [rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.conditions[0]] at hc
    obtain rfl : c = rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.conditions[0] := List.mem_singleton.1 hc
    read_log_square [CoverageReading.real, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting]
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hn : (-1 + x : ℝ) ≠ 0 := by linarith [show x < 1 from hx]
    have hp := sq_pos_of_ne_zero hn
    have h1 : ∃ k : ℤ, (1 : ℝ) = (k : ℝ) := ⟨1, by norm_num⟩
    have h2 : ∃ k : ℤ, (2 : ℝ) = (k : ℝ) := ⟨2, by norm_num⟩
    read_log_square [CoverageReading.real, rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAsPrinted,
      rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, hn, hp, h1, h2]

end OSR.Rubi
