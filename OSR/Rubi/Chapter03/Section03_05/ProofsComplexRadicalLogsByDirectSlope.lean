module

public import OSR.Rubi.Chapter03.Section03_05.ProofsComplexRadicalLogGerms
import OSR.Toolkit.EllipticRoot
import OSR.Rubi.Chapter03.Section03_05.ProofsRules016To019ByReduction
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.AnalyticRadicands
import OSR.FractionalPower.WithExt
import OSR.FractionalPower.PrincipalValues.ThinCuts
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section

/-! # Complex radical logarithms on moving and stationary square-root sheets -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

private theorem nonzero_quadratic_at_written_complex_point {a b c t : ℂ}
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hF : ∀ᶠ y in 𝓝 t, a+b*y+c*y^2 ∈ Complex.slitPlane ∨ a+b*y+c*y^2 = 0) :
    a+b*t+c*t^2 ∈ Complex.slitPlane := by
  let Q (y : ℂ) := a+b*y+c*y^2
  have hN : ∀ᶠ y in 𝓝[≠] t, Q y ≠ 0 := by
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · have ha := hn.resolve_right (by simp [hc, hb])
        simp [Q, hc, hb, ha]
      · simpa [Q, hc] using eventually_ne_zero_linear a hb t
    · exact eventually_ne_zero_quadratic a b hc t
  refine hF.self_of_nhds.resolve_right fun hz => ?_
  have hQa : AnalyticAt ℂ Q t := by fun_prop
  have hZ : ∀ᶠ y in 𝓝[≠] t, Q y = 0 := (eventually_zero_of_analytic_slit_or_zero hQa hF hz).filter_mono nhdsWithin_le_nhds
  obtain ⟨_, h1, h2⟩ := (hN.and hZ).exists
  exact h1 h2

private theorem locally_affine_complex_sqrt_at_repeated_root {a b c t : ℂ} (hc : c ≠ 0)
    (hΔ : b^2 - 4*a*c = 0) (ht : a+b*t+c*t^2 ∈ Complex.slitPlane) :
    ∃ k : ℂ, k^2 = c ∧
      ∀ᶠ y in 𝓝 t, ComplexFunctions.sqrt (a+b*y+c*y^2) = k*(y+b/(2*c)) := by
  let z := b/(2*c)
  let Q (y : ℂ) := a+b*y+c*y^2
  have hsq (y : ℂ) : c*(y+z)^2 = Q y := by
    dsimp [Q, z]
    field_simp [hc]
    linear_combination hΔ
  have hz : t + z ≠ 0 := by
    intro h
    exact Complex.slitPlane_ne_zero ht (show Q t = 0 by rw [← hsq t, h]; ring)
  let k := ComplexFunctions.sqrt (Q t)/(t+z)
  have hk : k^2 = c := by
    simp only [k, div_pow, show ComplexFunctions.sqrt (Q t)^2 = Q t by simp [ComplexFunctions.sqrt]]
    rw [← hsq t, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  refine ⟨k, hk, ?_⟩
  have hkt : k*(t+z) = ComplexFunctions.sqrt (Q t) := div_mul_cancel₀ _ hz
  have hr : 0 < (k*(t+z)).re := hkt ▸ re_sqrt_pos_of_mem_slitPlane ht
  have H : ContinuousAt (fun y : ℂ => (k*(y+z)).re) t := by fun_prop
  filter_upwards [H.eventually (Ioi_mem_nhds hr)] with y hy
  exact complex_functions_sqrt_eq_of_sq_eq hy (by rw [mul_pow, hk, hsq])

/-- In the repeated-root case the logarithm is either stationary on the
local square-root sheet, or its argument has the slope `2*e`. -/
private theorem repeated_root_log_affine_germ {a b c d e f t : ℂ} (hc : c ≠ 0)
    (hΔ : b^2 - 4*a*c = 0) (he : e^2 = c*f^2) (ht : a+b*t+c*t^2 ∈ Complex.slitPlane) :
    ∃ k : ℂ, k^2 = c ∧ (e+f*k = 0 ∨ e+f*k = 2*e) ∧
      ∀ᶠ y in 𝓝 t, d+e*y+f*ComplexFunctions.sqrt (a+b*y+c*y^2) =
        d+f*k*(b/(2*c))+(e+f*k)*y := by
  obtain ⟨k, hk, h⟩ := locally_affine_complex_sqrt_at_repeated_root hc hΔ ht
  have hv : (f*k)^2 = e^2 := by rw [mul_pow, hk, he, mul_comm]
  have h2 : f*k = e ∨ f*k = -e := sq_eq_sq_iff_eq_or_eq_neg.mp hv
  refine ⟨k, hk, h2.elim (fun h => Or.inr (by rw [h]; ring)) (fun h => Or.inl (by rw [h]; ring)), ?_⟩
  exact h.mono fun y hy => by rw [hy]; ring

local macro "complex_log_radical" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [$ts,*, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Complex.cpow_natCast, intValue?_eq_some_iff,
    PrincipalDomain.complex, foldSource, foldWithWeight,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, -eventually_and] $[$l]?)

abbrev logRadicalSlopeNum : Expr := foldA (foldM (foldM (.int 2) (foldV "e")) logRadicalRoot)
  (foldM (foldV "f") (foldA (foldV "b") (foldM (foldM (.int 2) (foldV "c")) (foldV "x"))))

/-- The cut expression is `1` on the stationary sheet and the actual log
argument on the moving sheet. This does not change the integrand. -/
abbrev logRadicalRepeatedCut : Expr := foldA (.int 1)
  (foldM (foldS logRadicalU (.int 1)) (foldD logRadicalSlopeNum
    (foldM (foldM (.int 4) (foldV "e")) logRadicalRoot)))

abbrev logRadicalComplexSlope (env : String → ℂ) (y : ℂ) : ℂ :=
  let s := ComplexFunctions.sqrt (logRadicalComplexQ env y)
  (2*env "e"*s + env "f"*(env "b"+2*env "c"*y))/(2*s)

abbrev logRadicalComplexCut (repeated : Bool) (env : String → ℂ) (y : ℂ) : ℂ :=
  if repeated then 1+(logRadicalComplexU env y-1)*logRadicalComplexSlope env y/(2*env "e")
  else logRadicalComplexU env y

private theorem complex_radical_log_slope (E : HeadInterpretation ℂ) (env : String → ℂ) {t : ℂ}
    (ht : logRadicalComplexQ env t ∈ Complex.slitPlane) :
    HasDerivAt (logRadicalComplexU env) (logRadicalComplexSlope env t) t := by
  have hq : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (logRadicalComplexQ env t) 2 :=
    ⟨by norm_num [intValue?_eq_some_iff], Or.inl ht⟩
  exact (Section03_05.hasDerivAt_linear_add_sqrt_quadratic (d := env "d") (e := env "e") (f := env "f")
    (SquareRootLaws.complex E) hq (Complex.slitPlane_ne_zero ht)).2

private theorem regular_complex_radical_log_slope_ne (env : String → ℂ) {t : ℂ}
    (ht : logRadicalComplexQ env t ∈ Complex.slitPlane) (hf : env "f" ≠ 0)
    (hΔ : env "b"^2 - 4*env "a"*env "c" ≠ 0) (hu : logRadicalComplexU env t ≠ 0)
    (he : env "e"^2 = env "c"*env "f"^2) : logRadicalComplexSlope env t ≠ 0 := by
  let s := ComplexFunctions.sqrt (logRadicalComplexQ env t)
  have hs : s^2 = logRadicalComplexQ env t := by simp [s, ComplexFunctions.sqrt]
  have hs0 : s ≠ 0 := fun h => Complex.slitPlane_ne_zero ht (by rw [← hs, h]; ring)
  intro hn
  have hN := (div_eq_zero_iff.mp hn).resolve_right (mul_ne_zero two_ne_zero hs0)
  have hI := Section03_05.linear_add_sqrt_derivative_product_identity (d := env "d")
    (f := env "f") (e := env "e") (by rw [he, add_neg_cancel]) hs
  rw [hN, zero_mul] at hI
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf) hΔ) hu)) hI.symm

private theorem repeated_sheet_cut_germ (E : HeadInterpretation ℂ) (env : String → ℂ) {t : ℂ}
    (ht : logRadicalComplexQ env t ∈ Complex.slitPlane) (he0 : env "e" ≠ 0)
    (hΔ : env "b"^2 - 4*env "a"*env "c" = 0) (he : env "e"^2 = env "c"*env "f"^2) :
    ((∀ᶠ y in 𝓝 t, logRadicalComplexU env y = logRadicalComplexU env t) ∧
      (∀ᶠ y in 𝓝 t, logRadicalComplexCut true env y = 1)) ∨
    (HasDerivAt (logRadicalComplexU env) (2*env "e") t ∧
      (logRadicalComplexCut true env =ᶠ[𝓝 t] logRadicalComplexU env)) := by
  have hc : env "c" ≠ 0 := left_ne_zero_of_mul (he ▸ pow_ne_zero 2 he0)
  obtain ⟨k, _, hk, hg⟩ := repeated_root_log_affine_germ hc hΔ he ht
  let s := env "e"+env "f"*k
  let A := env "d"+env "f"*k*(env "b"/(2*env "c"))
  have hG : logRadicalComplexU env =ᶠ[𝓝 t] (fun y => A+s*y) := hg
  have hp : ∀ᶠ y in 𝓝 t, logRadicalComplexQ env y ∈ Complex.slitPlane := by
    have hq : ContinuousAt (logRadicalComplexQ env) t := by fun_prop
    exact hq.eventually (Complex.isOpen_slitPlane.mem_nhds ht)
  have hh : ∀ᶠ y in 𝓝 t, logRadicalComplexSlope env y = s := by
    filter_upwards [hp, hG.eventually_nhds] with y hy heq
    have ha := (((hasDerivAt_id' y).const_mul s).const_add A).congr_of_eventuallyEq heq
    exact (complex_radical_log_slope E env hy).unique (by simpa using ha)
  rcases hk with hk | hk
  · left
    constructor
    · filter_upwards [hG] with y hy
      simpa [s, hk] using hy.trans (by rw [hG.self_of_nhds]; simp [s, hk])
    · filter_upwards [hh] with y hy
      simp [logRadicalComplexCut, hy, s, hk]
  · right
    constructor
    · exact (complex_radical_log_slope E env ht).congr_deriv (hh.self_of_nhds.trans hk)
    · filter_upwards [hh] with y hy
      change 1+(logRadicalComplexU env y-1)*logRadicalComplexSlope env y/(2*env "e") = _
      rw [hy, show s = 2*env "e" from hk, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero he0)]
      ring

/-- The selected chart is exactly the locus where the written log germ is
holomorphic, including the stationary sheet of a repeated root. -/
theorem repeated_complex_radical_log_cut_iff (E : HeadInterpretation ℂ) (env : String → ℂ) {t : ℂ}
    (ht : logRadicalComplexQ env t ∈ Complex.slitPlane) (he0 : env "e" ≠ 0)
    (hΔ : env "b"^2 - 4*env "a"*env "c" = 0) (he : env "e"^2 = env "c"*env "f"^2) :
    logRadicalComplexCut true env t ∈ Complex.slitPlane ↔
      logRadicalComplexU env t ∈ Complex.slitPlane ∨
        (∀ᶠ y in 𝓝 t, logRadicalComplexU env y = logRadicalComplexU env t) := by
  rcases repeated_sheet_cut_germ E env ht he0 hΔ he with ⟨hc, hh⟩ | ⟨hm, hh⟩
  · simp [hh.self_of_nhds, hc]
  · rw [hh.self_of_nhds, or_iff_left]
    intro hc
    have hD := (hasDerivAt_const t (logRadicalComplexU env t)).congr_of_eventuallyEq hc
    exact False.elim (mul_ne_zero two_ne_zero he0 (hm.unique hD))

private theorem complex_radical_log_chart_local (E : HeadInterpretation ℂ) (repeated : Bool)
    (env : String → ℂ) {t : ℂ} (ht : logRadicalComplexQ env t ∈ Complex.slitPlane)
    (hu : logRadicalComplexU env t ≠ 0) (he : env "e"^2 = env "c"*env "f"^2)
    (ha : if repeated then env "e" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" = 0
      else env "f" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" ≠ 0) :
    (logRadicalComplexCut repeated env t ∈ Complex.slitPlane →
      HasDerivAt (Complex.log ∘ logRadicalComplexU env)
        (logRadicalComplexSlope env t / logRadicalComplexU env t) t) ∧
    ContinuousAt (logRadicalComplexCut repeated env) t ∧
    (∃ᶠ y in 𝓝 t, logRadicalComplexCut repeated env y ∈ Complex.slitPlane) := by
  let U := logRadicalComplexU env
  have hU := complex_radical_log_slope E env ht
  have hlog (h : U t ∈ Complex.slitPlane) : HasDerivAt (Complex.log ∘ U)
      (logRadicalComplexSlope env t / U t) t :=
    ((Complex.hasDerivAt_log h).comp t hU).congr_deriv (by rw [div_eq_mul_inv, mul_comm])
  cases repeated
  · exact ⟨hlog, hU.continuousAt, frequently_mem_slitPlane_of_hasDerivAt hU
      (regular_complex_radical_log_slope_ne env ht ha.1 ha.2 hu he)⟩
  · rcases repeated_sheet_cut_germ E env ht ha.1 ha.2 he with ⟨hc, hh⟩ | ⟨hm, hh⟩
    · have hD := (hasDerivAt_const t (U t)).congr_of_eventuallyEq hc
      have H := (hasDerivAt_const t (Complex.log (U t))).congr_of_eventuallyEq
        (hc.mono fun _ hy => congrArg Complex.log hy)
      have hS : logRadicalComplexSlope env t = 0 := hU.unique hD
      refine ⟨fun _ => H.congr_deriv (by rw [hS, zero_div]), continuousAt_const.congr (show logRadicalComplexCut true env =ᶠ[𝓝 t] (fun _ => 1) from hh).symm, ?_⟩
      exact (hh.mono fun _ hy => hy ▸ Complex.one_mem_slitPlane).frequently
    · refine ⟨fun hs => hlog (by change logRadicalComplexU env t ∈ Complex.slitPlane; rwa [← hh.self_of_nhds]), hm.continuousAt.congr hh.symm, ?_⟩
      exact ((frequently_mem_slitPlane_of_hasDerivAt hm (mul_ne_zero two_ne_zero ha.1)).and_eventually hh).mono
        fun _ ⟨hs, hy⟩ => hy.symm ▸ hs

abbrev logRadicalSelection : Condition := .eq
  (foldA (.pow (foldV "e") (.int 2)) (foldM (foldM (.int (-1)) (foldV "c")) (.pow (foldV "f") (.int 2)))) (.int 0)

abbrev logRadicalDiscriminant : Expr := foldS (.pow (foldV "b") (.int 2))
  (foldM (foldM (.int 4) (foldV "a")) (foldV "c"))

abbrev logRadicalChartConditions (repeated weighted : Bool) : List Condition :=
  logRadicalSelection :: (if repeated then [.ne (foldV "e") (.int 0), .eq logRadicalDiscriminant (.int 0)]
    else [.ne (foldV "f") (.int 0), .ne logRadicalDiscriminant (.int 0)]) ++ logRadicalOrder weighted

abbrev logRadicalChartCutExpr (repeated : Bool) : Expr :=
  if repeated then logRadicalRepeatedCut else logRadicalU

/-- Integrate by parts using the true logarithmic slope, with the exact cut
for the selected square-root chart. -/
def logRadicalComplexChart (r : CalculusRule) (repeated weighted : Bool) : CalculusRule :=
  { logRadicalByDirectSlope r weighted with
    id := r.id ++ (if repeated then "ByComplexRepeatedRoot" else "ByComplexDirectSlope")
    conditions := logRadicalChartConditions repeated weighted
    offCutComplex := [logRadicalChartCutExpr repeated]
    excluded := [] }

private theorem complex_radical_cut_expr_domain (E : HeadInterpretation ℂ) (repeated weighted : Bool)
    (env : String → ℂ) (y : ℂ) (hq : logRadicalComplexQ env y ∈ Complex.slitPlane) (he : repeated = true → env "e" ≠ 0) :
    let r := logRadicalComplexChart (foldSource weighted) repeated weighted
    HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex r.varyingVariables (Function.update env "x" y) (logRadicalChartCutExpr repeated) ∧
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" y) (logRadicalChartCutExpr repeated) = logRadicalComplexCut repeated env y := by
  have h2 : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → y ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  have hs : ComplexFunctions.sqrt (logRadicalComplexQ env y) ≠ 0 := by
    intro h
    have hsq : ComplexFunctions.sqrt (logRadicalComplexQ env y)^2 = logRadicalComplexQ env y := by
      simp [ComplexFunctions.sqrt]
    exact Complex.slitPlane_ne_zero hq (by rw [← hsq, h]; ring)
  cases repeated <;> cases weighted <;>
    complex_log_radical [logRadicalComplexChart, logRadicalByDirectSlope, logRadicalChartCutExpr, logRadicalRepeatedCut, logRadicalSlopeNum, logRadicalU, logRadicalQ, logRadicalRoot, logRadicalComplexCut, logRadicalComplexSlope, logRadicalComplexU, logRadicalComplexQ, hq, h2, hs, he]
  all_goals ring

private theorem hasDerivAt_complex_log_weight_primitive (E : HeadInterpretation ℂ) {g m t : ℂ}
    (h : (PowerExtension.complexWithHeads E).powDefined (g*t) m) (hm : m ≠ -1) :
    HasDerivAt (fun y : ℂ => (g*y)^(m+1)/(g*(m+1))) ((g*t)^m) t := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have h0 := K.ne_zero _ _ h
  have hg := left_ne_zero_of_mul h0
  have ht := right_ne_zero_of_mul h0
  have hs : (PowerExtension.complexWithHeads E).powDefined (g*t) (m+1) := by
    simpa using K.shift_defined _ _ 1 h
  have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m+1) (by simpa using hs)
  simp only [zero_add] at h2
  have hh : (g*t)^(m+1) = (g*t)^m*(g*t) := by
    simpa [PowerExtension.complexWithHeads] using K.pow_add_int _ m 1 h0
  change HasDerivAt (fun y : ℂ => (g*y)^(m+1)) ((m+1)*g*(g*t)^(m+1)/(g*t)) t at h2
  refine (h2.div_const (g*(m+1))).congr_deriv ?_
  rw [hh]
  field_simp [hg, ht, show m+1 ≠ 0 by intro hh; exact hm (eq_neg_of_add_eq_zero_left hh)]

private theorem log_radical_complex_chart_holds (repeated weighted : Bool) :
    (logRadicalComplexChart (foldSource weighted) repeated weighted).HoldsForAllExponentsWithHeads [] .complex := by
  let r := logRadicalComplexChart (foldSource weighted) repeated weighted
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let D := HasValueOffCuts I P .complex r.varyingVariables
  let C := ConditionHoldsWithPrincipalValues I P .complex
  let V := evalWithPowers I P
  let c := logRadicalChartCutExpr repeated
  have hx : r.x = "x" := by cases weighted <;> rfl
  have hv : r.varyingVariables = (foldSource weighted).varyingVariables := by cases weighted <;> rfl
  have hShape : r.shape = .antiderivRec := by cases weighted <;> rfl
  have hf (env : String → ℂ) (y : ℂ) (hy : D (Function.update env "x" y) r.body) := by
    apply written_radical_log_values E weighted env y
    change HasValueOffCuts I P .complex (foldSource weighted).varyingVariables
      (Function.update env (foldSource weighted).x y) (foldSource weighted).body
    have hx' : (foldSource weighted).x = "x" := hx
    rw [hx', ← hv]; exact hy
  have hcoeff (env : String → ℂ) (hc : ∀ k ∈ r.conditions, C env k) :
      env "e"^2 = env "c"*env "f"^2 ∧ (if repeated then env "e" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" = 0
      else env "f" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" ≠ 0) ∧ (weighted = true → env "m" ≠ -1) := by
    have e := (hc logRadicalSelection (by simp [r, logRadicalComplexChart, logRadicalChartConditions])).2.2
    have he : env "e"^2 = env "c"*env "f"^2 := by
      apply eq_of_sub_eq_zero
      simpa [V, I, P, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_natCast, sub_eq_add_neg] using e
    refine ⟨he, ?_, fun hw => ?_⟩
    · cases repeated
      · have h1 := (hc (.ne (foldV "f") (.int 0)) (by simp [r, logRadicalComplexChart, logRadicalChartConditions])).2.2
        have h2 := (hc (.ne logRadicalDiscriminant (.int 0)) (by simp [r, logRadicalComplexChart, logRadicalChartConditions])).2.2
        exact ⟨by simpa [I, P, evalWithPowers] using h1,
          by simpa [I, P, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_natCast] using h2⟩
      · have h1 := (hc (.ne (foldV "e") (.int 0)) (by simp [r, logRadicalComplexChart, logRadicalChartConditions])).2.2
        have h2 := (hc (.eq logRadicalDiscriminant (.int 0)) (by simp [r, logRadicalComplexChart, logRadicalChartConditions])).2.2
        exact ⟨by simpa [I, P, evalWithPowers] using h1,
          by simpa [I, P, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_natCast] using h2⟩
    · have z := (hc (.ne (foldV "m") (.int (-1))) (by simp [r, logRadicalComplexChart,
          logRadicalChartConditions, logRadicalOrder, hw])).2.2
      simpa [I, P, evalWithPowers] using z
  have hqParam (env : String → ℂ) (hc : ∀ k ∈ r.conditions, C env k) : env "a" ≠ 0 ∨ env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    have ⟨he, hr, _⟩ := hcoeff env hc
    by_contra h
    have ⟨ha, hb, hC0⟩ : env "a" = 0 ∧ env "b" = 0 ∧ env "c" = 0 := by simpa using h
    cases repeated
    · exact hr.2 (by simp [ha, hb, hC0])
    · exact (pow_ne_zero 2 hr.1) (he.trans (by rw [hC0, zero_mul]))
  have hChartVal (env : String → ℂ) (hc : ∀ k ∈ r.conditions, C env k) (y : ℂ)
      (hq : logRadicalComplexQ env y ∈ Complex.slitPlane) :
      D (Function.update env "x" y) c ∧ V (Function.update env "x" y) c = logRadicalComplexCut repeated env y :=
    complex_radical_cut_expr_domain E repeated weighted env y hq (fun h =>
      let hG : env "e" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" = 0 := by
        simpa [h] using (hcoeff env hc).2.1
      hG.1)
  have hCV (vs : List String) : c.variesWith ("x" :: vs) = true := by
    cases repeated <;> simp [c, logRadicalChartCutExpr, logRadicalRepeatedCut, logRadicalU, Expr.variesWith, Expr.varList]
  have hCutEq (env : String → ℂ) (y : ℂ) :
      D (Function.update env "x" y) (undefinedOnBranchCutsOf r.body [c]) ↔
        D (Function.update env "x" y) r.body ∧ D (Function.update env "x" y) c ∧
        V (Function.update env "x" y) c ∈ Complex.slitPlane := by
    have hV : c.variesWith r.varyingVariables = true := by
      change c.variesWith (r.x :: _) = true; rw [hx]; exact hCV _
    have hhalf (n : ℤ) : (2 : ℂ)⁻¹ ≠ ↑n := by simpa [one_div] using (one_half_ne_int (𝕜 := ℂ) n)
    simp [D, V, I, P, undefinedOnBranchCutsOf, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff,
      hV, hhalf, PowerExtension.complexWithHeads, and_assoc]
  change r.HoldsOnDomainOffBranchCuts I P D C [c]
  refine ⟨?_, by simp [r, logRadicalComplexChart], ?_⟩
  · intro _ env hc t hF
    rw [hx] at hF ⊢
    have hV := hF.mono fun y hy => hf env y hy
    have hn := hqParam env hc
    have hq := nonzero_quadratic_at_written_complex_point hn (hV.mono fun _ hy => hy.1)
    have hQ : ContinuousAt (logRadicalComplexQ env) t := by fun_prop
    have hloc := complex_radical_log_chart_local E repeated env hq hV.self_of_nhds.2.1
      (hcoeff env hc).1 (hcoeff env hc).2.1
    refine (hloc.2.2.and_eventually ((hF.and (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds hq))).eventually_nhds)).mono ?_
    intro s ⟨hs, hNear⟩
    have hqs := hNear.self_of_nhds.2
    have hú := (hf env s hNear.self_of_nhds.1).2.1
    have h := (complex_radical_log_chart_local E repeated env hqs hú (hcoeff env hc).1 (hcoeff env hc).2.1).2.1
    filter_upwards [hNear, h.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with y hy hcut
    obtain ⟨hd, hv⟩ := hChartVal env hc y hy.2
    exact (hCutEq env y).2 ⟨hy.1, hd, hv ▸ hcut⟩
  · change r.HoldsOnDomain I P D C (undefinedOnBranchCutsOf r.body [c])
    simp only [CalculusRule.HoldsOnDomain, hShape, hx]
    intro env hc t hF
    have hBody := hF.mono fun y hy => (hCutEq env y).1 hy |>.1
    have hV := hBody.mono fun y hy => hf env y hy
    have hn := hqParam env hc
    have hq := nonzero_quadratic_at_written_complex_point hn (hV.mono fun _ hy => hy.1)
    have hQ : ContinuousAt (logRadicalComplexQ env) t := by fun_prop
    have hqd := hQ.eventually (Complex.isOpen_slitPlane.mem_nhds hq)
    have hD (y : ℂ) (hy : (if weighted then P.powDefined (env "g"*y) (env "m") else True)) :
        if weighted then P.powDefined (env "g"*y) (env "m"+1) ∧ env "g" ≠ 0 ∧ env "m"+1 ≠ 0 else True := by
      cases weighted
      · trivial
      · let K := PowerDerivativeLaws.complexWithHeads E
        exact ⟨by simpa using K.shift_defined _ _ 1 hy, left_ne_zero_of_mul (K.ne_zero _ _ hy),
          fun h => (hcoeff env hc).2.2 rfl (eq_neg_of_add_eq_zero_left h)⟩
    let A (y : ℂ) := if weighted then (env "g"*y)^(env "m"+1)/(env "g"*(env "m"+1)) else y
    let W := logRadicalComplexWeight weighted env
    let U := logRadicalComplexU env
    let K (y : ℂ) := logRadicalComplexSlope env y / U y
    have hA : HasDerivAt A (W t) t := by
      cases weighted
      · exact hasDerivAt_id t
      · exact hasDerivAt_complex_log_weight_primitive E (hV.self_of_nhds.2.2 rfl) ((hcoeff env hc).2.2 rfl)
    have hAtCut : logRadicalComplexCut repeated env t ∈ Complex.slitPlane := by
      rw [← (hChartVal env hc t hq).2]; exact ((hCutEq env t).1 hF.self_of_nhds).2.2
    have hL : HasDerivAt (Complex.log ∘ U) (K t) t :=
      (complex_radical_log_chart_local E repeated env hq hV.self_of_nhds.2.1
        (hcoeff env hc).1 (hcoeff env hc).2.1).1 hAtCut
    have hpow2 (y : ℂ) : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → y ≠ 0) := ⟨2, by norm_num, by norm_num⟩
    have hs (y : ℂ) (hy : logRadicalComplexQ env y ∈ Complex.slitPlane) :
        ComplexFunctions.sqrt (logRadicalComplexQ env y) ≠ 0 := by
      intro h
      have hsq : ComplexFunctions.sqrt (logRadicalComplexQ env y)^2 = logRadicalComplexQ env y := by
        simp [ComplexFunctions.sqrt]
      exact Complex.slitPlane_ne_zero hy (by rw [← hsq, h]; ring)
    have hW : ∀ᶠ y in 𝓝 t, (if weighted then P.powDefined (env "g"*y) (env "m"+1) ∧ env "g" ≠ 0 ∧ env "m"+1 ≠ 0 else True) ∧
        logRadicalComplexU env y ≠ 0 ∧ logRadicalComplexQ env y ∈ Complex.slitPlane := by
      filter_upwards [hV, hqd] with y hy hq
      exact ⟨hD y (by cases weighted; exact True.intro; exact hy.2.2 rfl), hy.2.1, hq⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi : i = ("I1", foldM (logRadicalPrimitiveWeight weighted) logRadicalRatio) := List.mem_singleton.1 hi
      subst i
      filter_upwards [hW] with y hy
      have hS := hs y hy.2.2
      have hu := hy.2.1
      have hq := hy.2.2
      have good := hy.1
      cases weighted <;> complex_log_radical [D, I, P, r, logRadicalComplexChart, logRadicalByDirectSlope,
        logRadicalPrimitiveWeight, logRadicalRatio, logRadicalQ, logRadicalRoot, logRadicalU, hpow2 y,
        logRadicalComplexU, logRadicalComplexQ, hS, hu, hq, ← hv]
      simpa [P, PowerExtension.complexWithHeads] using good
    · intro Φ hΦ
      have hp := hΦ ("I1", foldM (logRadicalPrimitiveWeight weighted) logRadicalRatio) (List.mem_singleton_self _)
      have hp' : HasDerivAt (Φ "I1") (A t*K t) t := by
        cases weighted <;> simpa [V, I, P, A, K, U, logRadicalPrimitiveWeight, logRadicalRatio,
          logRadicalComplexSlope, logRadicalComplexU, logRadicalComplexQ, logRadicalQ, logRadicalRoot,
          logRadicalU, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          PowerExtension.complexWithHeads, Function.update, Complex.cpow_natCast, div_div, ← hv] using hp
      refine ⟨?_, ?_⟩
      · filter_upwards [hW] with y hy
        have hu := hy.2.1
        have hq := hy.2.2
        have good := hy.1
        cases weighted <;> complex_log_radical [D, I, P, r, logRadicalComplexChart, logRadicalByDirectSlope,
          logRadicalPrimitiveWeight, logRadicalQ, logRadicalRoot, logRadicalU, hpow2 y, assignmentWithIntegralValues,
          logRadicalComplexU, logRadicalComplexQ, hu, hq]
        simpa [P, PowerExtension.complexWithHeads] using good
      · have HH : HasDerivAt (fun y => A y * Complex.log (U y) - Φ "I1" y)
            (W t * Complex.log (U t)) t := ((hA.fun_mul hL).sub hp').congr_deriv (by simp only [Function.comp_apply]; ring)
        cases repeated <;> cases weighted <;> simpa [V, I, P, A, U, W, c, logRadicalChartCutExpr,
          logRadicalPrimitiveWeight, logRadicalQ, logRadicalRoot, logRadicalU, logRadicalComplexU,
          logRadicalComplexQ, logRadicalComplexWeight, logRadicalComplexChart, logRadicalByDirectSlope, r,
          evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          PowerExtension.complexWithHeads, Function.update, Complex.cpow_natCast, foldSource,
          rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
          rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
          rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
          rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction,
          assignmentWithIntegralValues, undefinedOnBranchCutsOf, Function.comp_def] using HH

/-- The printed radical logarithm on its nondegenerate complex chart. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope : CalculusRule :=
  { logRadicalComplexChart rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted false false with
    id := "integration.rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:16"
    conditions := logRadicalChartConditions false false }

def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope.heads : List HeadSemantics := []

theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope_holds_complex :
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope.heads .complex :=
  log_radical_complex_chart_holds false false

/-- The printed radical logarithm on its repeated-root sheets. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot : CalculusRule :=
  { logRadicalComplexChart rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted true false with
    id := "integration.rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:16"
    conditions := logRadicalChartConditions true false }

def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot.heads : List HeadSemantics := []

theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot_holds_complex :
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot.heads .complex :=
  log_radical_complex_chart_holds true false

/-- The printed radical logarithm on its nondegenerate complex chart. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope : CalculusRule :=
  { logRadicalComplexChart rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted false true with
    id := "integration.rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:18"
    conditions := logRadicalChartConditions false true }

def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope.heads : List HeadSemantics := []

theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope_holds_complex :
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope.heads .complex :=
  log_radical_complex_chart_holds false true

/-- The printed radical logarithm on its repeated-root sheets. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot : CalculusRule :=
  { logRadicalComplexChart rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted true true with
    id := "integration.rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:18"
    conditions := logRadicalChartConditions true true }

def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot.heads : List HeadSemantics := []

theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot_holds_complex :
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot.heads .complex :=
  log_radical_complex_chart_holds true true

end OSR.Rubi
