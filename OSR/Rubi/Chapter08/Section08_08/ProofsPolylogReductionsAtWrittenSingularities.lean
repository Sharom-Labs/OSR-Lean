module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.RealCounterexample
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
    legacyId := none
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
    legacyId := none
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

end OSR.Rubi
