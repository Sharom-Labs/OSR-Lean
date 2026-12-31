module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.RealCounterexample
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.PolyLog
import OSR.Toolkit.PowerSubstitution
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.FractionalPower.PrincipalValues.Transfer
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

end OSR.Rubi
