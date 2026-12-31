module

public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.JumpNoAntiderivative

import OSR.Toolkit.PolyLog
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Undefined written factors in two polylogarithm reductions -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private def zeroInterceptSample {K : Type} [Ring K] (s : String) : K :=
  if s = "a" then 0 else if s = "m" then -2 else if s = "c" then -1 else 1

private def zeroOrderSample {K : Type} [Ring K] (s : String) : K :=
  if s = "a" then -1 else if s = "c" then 2 else 1

local macro "poly_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Function.update,
    evalWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.args, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.complexWithHeads, Real.rpow_one, Real.rpow_zero, Real.rpow_neg_one,
    Complex.cpow_one, Complex.cpow_zero, Complex.cpow_neg_one])

/-- The release tests are the order tests, not a test of the new written factor. -/
def rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted : CalculusRule :=
  { rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction with
    id := "integration.rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted"
    conditions := [.gt (.var "r") (.int 0)] }

def rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads : List HeadSemantics := [Heads.polyLog]

/-- At `x=1` the sample has a regular source but `p(x) q = 0` in the written denominator. -/
theorem rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted_not_holds_real :
    ¬ rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.HoldsForAllExponentsWithHeads rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := { E₀ with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads := hE₀
  have pl := PolyLogDerivativeLaws.real hE
  have hold := h.2 E hE
  let r := rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (zeroOrderSample (K := ℝ)) 1 ?_ ?_ ?_ hold
  · intro j hj
    simp only [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, List.mem_singleton] at hj
    subst j; rfl
  · intro c hc
    simp only [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c;
      poly_defined [zeroOrderSample, show ∃ k : ℤ, (-2 : ℝ) = ↑k from ⟨-2, by norm_num⟩]
  · filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with x hv
    change (1 / 2 : ℝ) < x at hv
    have h0 : (0 : ℝ) < x := by linarith
    have hlog : (0 : ℝ) < 2 * x := by positivity
    have hl := Real.log_pos (show 1 < 2 * x by linarith)
    have he : E₀.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -1] := (pl.dom 1 (-1)).2 (by norm_num)
    poly_defined [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, zeroOrderSample, E, h0, h0.ne', hlog, hl, he]
  · intro Φ
    poly_defined [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, zeroOrderSample, E]

/-- At `x=1` the sample has a regular source but `p(x) q = 0` in the written denominator. -/
theorem rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted_not_holds_complex :
    ¬ rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.HoldsForAllExponentsWithHeads rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := { E₀ with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads := hE₀
  have pl := PolyLogDerivativeLaws.complex hE
  have hold := holdsOnDomain_body_of_holdsForAllExponentsWithHeads h ⟨rfl, rfl⟩ hE
  let r := rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (zeroOrderSample (K := ℂ)) 1 ?_ ?_ ?_ hold
  · intro j hj
    simp only [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, List.mem_singleton] at hj
    subst j; rfl
  · intro c hc
    simp only [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c;
      poly_defined [zeroOrderSample, show ∃ k : ℤ, (-2 : ℂ) = ↑k from ⟨-2, by norm_num⟩]
  · have hn : ∀ᶠ x : ℂ in 𝓝 1, 1 / 2 < x.re :=
      Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hn] with x hv
    have hs : x ∈ Complex.slitPlane := Or.inl (by linarith)
    have he : E₀.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -1] := (pl.dom 1 (-1)).2 (Or.inr (by norm_num))
    have h2x : (2 : ℂ) * x ≠ 0 := mul_ne_zero two_ne_zero (Complex.slitPlane_ne_zero hs)
    have hl : Complex.log (2 * x) ≠ 0 := by
      intro hlog
      have hh := Complex.exp_log h2x
      rw [hlog, Complex.exp_zero] at hh
      have hreal := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hreal
      linarith
    poly_defined [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, zeroOrderSample, E, hs, Complex.slitPlane_ne_zero hs, h2x, he, hl, show ∃ k : ℤ, (1 : ℂ) = ↑k from ⟨1, by norm_num⟩]
  · intro Φ
    poly_defined [r, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction, zeroOrderSample, E]

/-- The release tests are the order tests, not a test of the new written factor. -/
def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted : CalculusRule :=
  { rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction with
    id := "integration.rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted"
    conditions := [.gt (.var "n") (.int 0), .int (.var "m"), .ne (.var "m") (.int (-1))] }

def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads : List HeadSemantics := [Heads.polyLog]

/-- At `x=1`, `a=0` and `m=-2` make the written result contain `0⁻¹` despite a regular source. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted_not_holds_real :
    ¬ rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have pl := PolyLogDerivativeLaws.real hE
  have hold := h.2 E hE
  let r := rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (zeroInterceptSample (K := ℝ)) 1 ?_ ?_ ?_ hold
  · intro j hj
    simp only [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, List.mem_singleton] at hj
    subst j; rfl
  · intro c hc
    simp only [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      poly_defined [zeroInterceptSample, show ∃ k : ℤ, (-2 : ℝ) = ↑k from ⟨-2, by norm_num⟩]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hv
    change (0 : ℝ) < x at hv
    have he : E.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -x] := (pl.dom 1 (-x)).2 (by change -x < 1; linarith)
    poly_defined [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, zeroInterceptSample, hv, hv.ne', he]
  · intro Φ
    poly_defined [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, zeroInterceptSample]

/-- At `x=1`, `a=0` and `m=-2` make the written result contain `0⁻¹` despite a regular source. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have pl := PolyLogDerivativeLaws.complex hE
  have hold := holdsOnDomain_body_of_holdsForAllExponentsWithHeads h ⟨rfl, rfl⟩ hE
  let r := rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (zeroInterceptSample (K := ℂ)) 1 ?_ ?_ ?_ hold
  · intro j hj
    simp only [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, List.mem_singleton] at hj
    subst j; rfl
  · intro c hc
    simp only [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      poly_defined [zeroInterceptSample, show ∃ k : ℤ, (-2 : ℂ) = ↑k from ⟨-2, by norm_num⟩]
  · have hn : ∀ᶠ x : ℂ in 𝓝 1, 0 < x.re :=
      Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hn] with x hv
    have hs : x ∈ Complex.slitPlane := Or.inl hv
    have he : E.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -x] := (pl.dom 1 (-x)).2 (Or.inr (by simp [Complex.neg_re]; linarith))
    poly_defined [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, zeroInterceptSample, hs, Complex.slitPlane_ne_zero hs, he]
  · intro Φ
    poly_defined [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, zeroInterceptSample]

/-- Integrate by parts using the monomial primitive with zero integration constant. -/
def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts : CalculusRule :=
  let slope := Expr.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))
  let arg := Expr.app2 .mul (.var "c") (.pow slope (.var "p"))
  let order := Expr.app2 .add (.var "m") (.int 1)
  let weight := Expr.app2 .mul (.var "x") (.pow (.var "x") (.var "m"))
  let poly := Expr.head ⟨"rubi1", "PolyLog"⟩ (.args [.app2 .add (.var "n") (.int (-1)), arg])
  { rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted with
    id := "integration.rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts"
    result := .app2 .mul (.pow order (.int (-1))) (.app2 .sub
      (.app2 .mul (.var "x") rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.body)
      (.app2 .mul (.app2 .mul (.var "p") (.var "b")) (.var "I1")))
    integrals := [("I1", .app2 .mul (.app2 .mul weight poly) (.pow slope (.int (-1))))] }

def rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.heads : List HeadSemantics := rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads

private theorem polylog_monomial_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}
    (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.conditions rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.body rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.result rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, K.pow_neg_one, -eventually_and] at hcs hF ⊢
  obtain ⟨_, _, hm⟩ := hcs
  have hm1 : env "m" + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hp := hF.mono fun _ h => h.2.1
  have hx := hF.mono fun _ h => h.1
  have hD := hF.mono fun _ h => h.2.2
  have hx0 := K.ne_zero _ _ hx.self_of_nhds
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨?_, fun Φ HΦ => ⟨?_, ?_⟩⟩
  · exact hF.mono fun v h => ⟨⟨h.1, h.2⟩, .inl (K.ne_zero _ _ h.2.1)⟩
  · exact hF.mono fun _ h => ⟨.inl hm1, h⟩
  · have hpoly := pl.hasDerivAt_affine_pow K (s := env "n" + -1) hp.self_of_nhds hD.self_of_nhds
      (A.ne_zero _ _ hp.self_of_nhds)
    rw [neg_add_cancel_right] at hpoly
    have hLead := (hasDerivAt_id' t).fun_mul ((K.hasDerivAt_pow_div hx.self_of_nhds).fun_mul hpoly)
    refine ((hLead.sub (HΦ.const_mul (env "p" * env "b"))).const_mul _).congr_deriv ?_
    field_simp
    ring

/-- The monomial primitive requires no nonzero affine coefficients in the real domain. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts_holds_real :
    rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.HoldsForAllExponentsWithHeads rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.heads, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads, Heads.polyLog],
    fun E hE => polylog_monomial_parts (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PolyLogDerivativeLaws.real hE)⟩

/-- The monomial primitive requires no nonzero affine coefficients in the complex domain. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts_holds_complex :
    rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.HoldsForAllExponentsWithHeads rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts.heads, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads, Heads.polyLog],
    fun E hE => polylog_monomial_parts (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PolyLogDerivativeLaws.complex hE)⟩

local macro "poly_coverage" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [CoverageReading.real, CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.complexWithHeads,$ts,*, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Function.update,
    evalWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.args, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.complexWithHeads, Real.rpow_one, Real.rpow_zero, Real.rpow_neg_one,
    Complex.cpow_one, Complex.cpow_zero, Complex.cpow_neg_one])

private theorem polylog_zero_intercept_source_real (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads) :
    (CoverageReading.real E).SourceAt rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted zeroInterceptSample 1 := by
  have pl := PolyLogDerivativeLaws.real hE
  let r := rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      poly_coverage [zeroInterceptSample, show ∃ k : ℤ, (-2 : ℝ) = ↑k from ⟨-2, by norm_num⟩]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hv
    change (0 : ℝ) < x at hv
    have he : E.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -x] := (pl.dom 1 (-x)).2 (by change -x < 1; linarith)
    poly_coverage [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, zeroInterceptSample, hv, hv.ne', he]

/-- The monomial by-parts formula covers the whole written real source. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted_covered_by_variants_real :
    rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.CoveredByVariants rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads [rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts] .real := by
  refine ⟨by simp, ?_, ?_, fun E _ env t h => ⟨rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts, by simp, h⟩⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads
      (by simp [AllHeadsHaveMeaning, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads, Heads.polyLog])
    exact ⟨E, zeroInterceptSample, 1, hE, polylog_zero_intercept_source_real E hE⟩

private theorem polylog_zero_intercept_source_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads) :
    (CoverageReading.complex E).SourceAt rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted zeroInterceptSample 1 := by
  have pl := PolyLogDerivativeLaws.complex hE
  let r := rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      poly_coverage [zeroInterceptSample, show ∃ k : ℤ, (-2 : ℂ) = ↑k from ⟨-2, by norm_num⟩]
  · have hn : ∀ᶠ x : ℂ in 𝓝 1, 0 < x.re :=
      Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hn] with x hv
    have hs : x ∈ Complex.slitPlane := Or.inl hv
    have he : E.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -x] := (pl.dom 1 (-x)).2 (Or.inr (by simp [Complex.neg_re]; linarith))
    poly_coverage [r, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction, zeroInterceptSample, hs, Complex.slitPlane_ne_zero hs, he]

/-- The monomial by-parts formula covers the whole written complex source. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted_covered_by_variants_complex :
    rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.CoveredByVariants rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads [rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts] .complex := by
  refine ⟨by simp, ?_, ?_, fun E _ env t h => ⟨rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionByMonomialParts, by simp, h⟩⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads
      (by simp [AllHeadsHaveMeaning, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionAsPrinted.heads, Heads.polyLog])
    exact ⟨E, zeroInterceptSample, 1, hE, polylog_zero_intercept_source_complex E hE⟩

private def spikeSample {K : Type} [Ring K] (s : String) : K :=
  if s = "a" then -1 else if s = "n" then 0 else 1

private def spikeHead {K : Type} [Ring K] [DecidableEq K] (E : HeadInterpretation K) : HeadInterpretation K :=
  { E with fn := fun _ xs => if xs = [2] then 1 else 0, fnDefined := fun _ _ => True }

local notation "R₁₀" => rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted

private theorem spike_source_real {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads) {y : ℝ} (hy : 1 < y) :
    (CoverageReading.real (spikeHead E)).defined R₁₀ (Function.update spikeSample "x" y) (R₁₀).body ∧
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation (spikeHead E))
      (PowerExtension.realWithHeads (spikeHead E)) (Function.update spikeSample "x" y) (R₁₀).body =
      (if y = 2 then (-2 / 3 : ℝ) else -1 / 2) * Real.log y / y := by
  have pl := PolyLogDerivativeLaws.real hE
  have hpos : 0 < y := by linarith
  have hl := Real.log_pos hy
  have hD1 := (pl.dom 0 (-1)).2 (show (-1 : ℝ) < 1 by norm_num)
  have hD2 := (pl.dom 0 (-2)).2 (show (-2 : ℝ) < 1 by norm_num)
  have hV1 := (pl.head 0 (-1)).trans (Heads.realPolyLog_zero_left (by norm_num))
  have hV2 := (pl.head 0 (-2)).trans (Heads.realPolyLog_zero_left (by norm_num))
  change E.headDefined _ _ at hD1 hD2
  change E.head _ _ = _ at hV1 hV2
  rcases eq_or_ne y 2 with rfl | hy2
  · poly_defined [CoverageReading.real, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction,
      spikeHead, spikeSample, hD2, hV2, hl, div_eq_mul_inv, mul_comm]
  · poly_defined [CoverageReading.real, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction,
      spikeHead, spikeSample, hy2, hpos, hpos.ne', hl, hD1, hV1, div_eq_mul_inv, mul_comm]

private theorem spike_source_complex {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads) {y : ℂ} (hy : 1 < y.re) :
    (CoverageReading.complex (spikeHead E)).defined R₁₀ (Function.update spikeSample "x" y) (R₁₀).body ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (spikeHead E))
      (PowerExtension.complexWithHeads (spikeHead E)) (Function.update spikeSample "x" y) (R₁₀).body =
      (if y = 2 then (-2 / 3 : ℂ) else -1 / 2) * Complex.log y / y := by
  have pl := PolyLogDerivativeLaws.complex hE
  have hslit : y ∈ Complex.slitPlane := Or.inl (by linarith)
  have hy0 := Complex.slitPlane_ne_zero hslit
  have hl : Complex.log y ≠ 0 := by
    intro he
    have hh := Complex.exp_log hy0
    rw [he, Complex.exp_zero] at hh
    simp [← hh] at hy
  have hInt : ∃ k : ℤ, (1 : ℂ) = ↑k := ⟨1, by norm_num⟩
  have hneg1 : (-1 : ℂ) ∈ Heads.polyLogPlane := Or.inr (by norm_num)
  have hneg2 : (-2 : ℂ) ∈ Heads.polyLogPlane := Or.inr (by norm_num)
  have hD1 := (pl.dom 0 (-1)).2 hneg1
  have hD2 := (pl.dom 0 (-2)).2 hneg2
  have hV1 := (pl.head 0 (-1)).trans (Heads.complexPolyLog_zero_left hneg1)
  have hV2 := (pl.head 0 (-2)).trans (Heads.complexPolyLog_zero_left hneg2)
  change E.headDefined _ _ at hD1 hD2
  change E.head _ _ = _ at hV1 hV2
  rcases eq_or_ne y 2 with rfl | hy2
  · poly_defined [CoverageReading.complex, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction,
      spikeHead, spikeSample, hD2, hV2, hl, hInt, Complex.mem_slitPlane_iff, div_eq_mul_inv, mul_comm]
  · poly_defined [CoverageReading.complex, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted, rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction,
      spikeHead, spikeSample, hy2, hslit, hy0, hl, hInt, hD1, hV1, div_eq_mul_inv, mul_comm]

/-- On a regular written real source the unrestricted function `p` can change
one value of the integrand, making a local antiderivative impossible. -/
theorem rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted_no_local_antiderivative_real :
    ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
      E.Admits HeadSemantics.real rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads ∧
      (CoverageReading.real E).SourceAt R₁₀ env t ∧
      ¬∃ F : ℝ → ℝ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" v) (R₁₀).body) v := by
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real
    rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads polyLog_allHeadsHaveMeaning_real
  let E := spikeHead E₀
  let f := fun v : ℝ => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
    (PowerExtension.realWithHeads E) (Function.update spikeSample "x" v) (R₁₀).body
  have hn : ∀ᶠ v : ℝ in 𝓝 2, 1 < v := Ioi_mem_nhds (by norm_num)
  refine ⟨E, spikeSample, 2, hE₀, ⟨?_, hn.mono fun _ hv => (spike_source_real hE₀ hv).1⟩, ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    poly_defined [CoverageReading.real, spikeSample]
  · rintro ⟨F, hF⟩
    let g := fun v : ℝ => (-1 / 2 : ℝ) * Real.log v / v
    have hG : ∀ᶠ v : ℝ in 𝓝 2, HasDerivAt (fun v => (-1 / 4 : ℝ) * Real.log v ^ 2) (g v) v := by
      filter_upwards [hn] with v hv
      have hv0 : v ≠ 0 := by linarith
      refine (((Real.hasDerivAt_log hv0).pow 2).const_mul (-1 / 4)).congr_deriv ?_
      simp [g, div_eq_mul_inv]
      ring
    have hfg : f =ᶠ[𝓝[>] (2 : ℝ)] g := by
      have hgt : ∀ᶠ v : ℝ in 𝓝[>] 2, 2 < v := self_mem_nhdsWithin
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds, hgt] with v hv hgt
      simpa [g, hgt.ne'] using (spike_source_real hE₀ hv).2
    have he := eq_derivative_of_agree_right_real (f := f) hF hG hfg
    dsimp only [f, E] at he

    rw [(spike_source_real hE₀ (y := 2) (by norm_num)).2] at he
    norm_num [g, div_eq_mul_inv] at he

/-- The complex source has the same obstruction, without approaching any cut. -/
theorem rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted_no_local_antiderivative_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads ∧
      (CoverageReading.complex E).SourceAt R₁₀ env t ∧
      ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) (R₁₀).body) v := by
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex
    rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionAsPrinted.heads polyLog_allHeadsHaveMeaning_complex
  let E := spikeHead E₀
  let f := fun v : ℂ => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) (Function.update spikeSample "x" v) (R₁₀).body
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hn : ∀ᶠ v : ℂ in 𝓝 2, 1 < v.re := Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds h2)
  refine ⟨E, spikeSample, 2, hE₀, ⟨?_, hn.mono fun _ hv => (spike_source_complex hE₀ hv).1⟩, ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    poly_defined [CoverageReading.complex, spikeSample]
  · rintro ⟨F, hF⟩
    let g := fun v : ℂ => (-1 / 2 : ℂ) * Complex.log v / v
    have hgc : ContinuousAt g 2 := by
      have hh := (Complex.hasDerivAt_log (z := 2) (Or.inl (by norm_num))).continuousAt
      exact ((continuousAt_const.mul hh).div continuousAt_id (by norm_num) : ContinuousAt g 2)
    have hfg : f =ᶠ[𝓝[≠] (2 : ℂ)] g := by
      have hne : ∀ᶠ v : ℂ in 𝓝[≠] 2, v ≠ 2 := self_mem_nhdsWithin
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds, hne] with v hv hne
      simpa [g, hne] using (spike_source_complex hE₀ hv).2
    have hf := continuousAt_of_antiderivative (f := f) hF
    have he := tendsto_nhds_unique (hf.continuousWithinAt.congr' hfg) hgc.continuousWithinAt
    dsimp only [f, E] at he

    rw [(spike_source_complex hE₀ h2).2] at he
    have hl : Complex.log (2 : ℂ) ≠ 0 := by
      intro he
      have hh := Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)
      rw [he, Complex.exp_zero] at hh
      norm_num at hh
    have hm : (-2 / 3 : ℂ) * Complex.log 2 = (-1 / 2 : ℂ) * Complex.log 2 := by
      simpa [g] using he
    exact (by norm_num : (-2 / 3 : ℂ) ≠ -1 / 2) (mul_right_cancel₀ hl hm)

end OSR.Rubi
