module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedLocallyConstantFactor
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def sineUpperEndpoint : Expr := .app2 .add (.var "a") (.var "b")
def sineLowerEndpoint : Expr := .app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))
def sineAffineRadicand : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
def sineRadicandDividedByLowerEndpoint : Expr :=
  .app2 .mul sineAffineRadicand (.pow sineLowerEndpoint (.int (-1)))

private noncomputable def negativeSineEndpointSample (s : String) : ℝ :=
  if s = "c" then -(Real.pi / 2) else if s = "a" then -1 else if s = "b" then -2 else 1

private theorem positive_near_negative_sine : ∀ᶠ x : ℝ in 𝓝 0,
    0 < -1 + -2 * Real.sin (-(Real.pi / 2) + x) := by
  have H : Continuous (fun x : ℝ => -1 + -2 * Real.sin (-(Real.pi / 2) + x)) := by fun_prop
  exact H.continuousAt.eventually (Ioi_mem_nhds (by norm_num [Real.sin_neg]))

local macro "sine_endpoint_sample" "[" ts:Lean.Parser.Tactic.simpLemma,+ "]" : tactic =>
  `(tactic| norm_num [$ts,*, negativeSineEndpointSample, sineUpperEndpoint, sineLowerEndpoint,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Function.update, realWithHeads_pow,
    pow_defined_iff_real, Real.rpow_neg_one, Real.sin_neg, intValue?_eq_some_iff])

/-- Build the original release chart without changing its source or result. -/
def originalSineEndpointChart (r : CalculusRule) (id : String) : CalculusRule :=
  { r with
    id := id
    conditions := [.ge (.int 0) sineUpperEndpoint,
      .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

/-- The release requires unequal squared coefficients and a nonpositive upper endpoint. -/
def rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted : CalculusRule :=
  originalSineEndpointChart rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting
    "integration.rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted"

def rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `a=-1`, `b=-2` and phase `−π/2` the source radicand is positive, but the written residual normalizes by `−3`. -/
theorem rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted_not_holds_real :
    ¬ rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD := h.2 E hE
  let r := rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl negativeSineEndpointSample (0 : ℝ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted, rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting]) ?_ hD
  · intro x hx
    simp only [r, rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted, originalSineEndpointChart, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> sine_endpoint_sample [one_mul]
  · filter_upwards [positive_near_negative_sine] with x hx
    have hx' : 0 < -1 + -(2 * Real.sin (-(Real.pi / 2) + x)) := by linarith
    have hn : 2 * Real.sin (-(Real.pi / 2) + x) ≤ -1 := by linarith
    have hq := (Real.sqrt_pos.2 hx').ne'
    sine_endpoint_sample [r, originalSineEndpointChart, rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted, rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting, hn, hq]
  · sine_endpoint_sample [r, originalSineEndpointChart, rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingAsPrinted, rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting]

/-- Divide by the positive opposite endpoint rather than the nonpositive written endpoint. -/
def rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint : CalculusRule :=
  { rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting with
    id := "integration.rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint"
    conditions := [.gt sineLowerEndpoint (.int 0)]
    result := .app2 .mul (.app2 .root sineLowerEndpoint (.int 2)) (.var "I1")
    integrals := [("I1", (.app2 .root sineRadicandDividedByLowerEndpoint (.int 2)))]
    offCutComplex := [] }

def rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint.heads : List HeadSemantics := []

/-- The constant endpoint factor is valid everywhere on a defined real source neighborhood. -/
theorem rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint_holds_real :
    rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  have hpos := hc _ List.mem_cons_self
  simp [sineLowerEndpoint, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hpos
  let l := env "a" - env "b"
  have hp : 0 < l := by simpa [l, sub_eq_add_neg] using hpos
  let R (x : ℝ) := env "a" + env "b" * Real.sin (env "c" + env "d" * x)
  have fac (x : ℝ) : R x = l * (R x * l⁻¹) := by field_simp
  have hscale (x : ℝ) : Real.sqrt (R x) = Real.sqrt l * Real.sqrt (R x * l⁻¹) := by
    nth_rw 1 [fac x]
    exact Real.sqrt_mul hp.le _
  have hroot (v : ℝ) : (0 ≤ R v) → 0 ≤ R v * l⁻¹ :=
    fun hv => mul_nonneg hv (inv_nonneg.2 hp.le)
  refine ⟨fun _ => Real.sqrt l, hasDerivAt_const t _, ?_, ?_⟩
  · simp [rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint, rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting, sineRadicandDividedByLowerEndpoint,
      sineAffineRadicand, sineLowerEndpoint, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, Function.update, realWithHeads_pow, Real.rpow_neg_one, l, R, sub_eq_add_neg]
    simpa [R, l, sub_eq_add_neg] using hscale t
  · filter_upwards [hF] with v hv
    simp [rubi04_01_01_01Rule025SqrtOfLinearInSinRewritingWithOppositeSineEndpoint, rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting, sineRadicandDividedByLowerEndpoint,
      sineAffineRadicand, sineLowerEndpoint, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, Function.update, realWithHeads_pow, Real.rpow_neg_one, pow_defined_iff_real,
      Real.sqrt_ne_zero', intValue_real_two, intValue_real_neg_one, l, R, sub_eq_add_neg] at hv ⊢
    have hpV := hroot v (by simpa [R] using hv)
    exact ⟨⟨Or.inl (ne_of_gt hp), hpV⟩, hpos.le⟩

/-- The release requires unequal squared coefficients and a nonpositive upper endpoint. -/
def rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted : CalculusRule :=
  originalSineEndpointChart rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting
    "integration.rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted"

def rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `a=-1`, `b=-2` and phase `−π/2` the source radicand is positive, but the written residual normalizes by `−3`. -/
theorem rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted_not_holds_real :
    ¬ rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD := h.2 E hE
  let r := rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl negativeSineEndpointSample (0 : ℝ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting]) ?_ hD
  · intro x hx
    simp only [r, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted, originalSineEndpointChart, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> sine_endpoint_sample [one_mul]
  · filter_upwards [positive_near_negative_sine] with x hx
    have hx' : 0 < -1 + -(2 * Real.sin (-(Real.pi / 2) + x)) := by linarith
    have hn : 2 * Real.sin (-(Real.pi / 2) + x) ≤ -1 := by linarith
    have hq := (Real.sqrt_pos.2 hx').ne'
    sine_endpoint_sample [r, originalSineEndpointChart, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting, hn, hq]
  · sine_endpoint_sample [r, originalSineEndpointChart, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingAsPrinted, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting]

/-- Divide by the positive opposite endpoint rather than the nonpositive written endpoint. -/
def rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint : CalculusRule :=
  { rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting with
    id := "integration.rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint"
    conditions := [.gt sineLowerEndpoint (.int 0)]
    result := .app2 .mul (.pow (.app2 .root sineLowerEndpoint (.int 2)) (.int (-1))) (.var "osrIntegral1")
    integrals := [("osrIntegral1", (.pow (.app2 .root sineRadicandDividedByLowerEndpoint (.int 2)) (.int (-1))))]
    offCutComplex := [] }

def rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint.heads : List HeadSemantics := []

/-- The constant endpoint factor is valid everywhere on a defined real source neighborhood. -/
theorem rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint_holds_real :
    rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  have hpos := hc _ List.mem_cons_self
  simp [sineLowerEndpoint, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hpos
  let l := env "a" - env "b"
  have hp : 0 < l := by simpa [l, sub_eq_add_neg] using hpos
  let R (x : ℝ) := env "a" + env "b" * Real.sin (env "c" + env "d" * x)
  have fac (x : ℝ) : R x = l * (R x * l⁻¹) := by field_simp
  have hscale (x : ℝ) : Real.sqrt (R x) = Real.sqrt l * Real.sqrt (R x * l⁻¹) := by
    nth_rw 1 [fac x]
    exact Real.sqrt_mul hp.le _
  have hroot (v : ℝ) : (0 < R v) → 0 < R v * l⁻¹ :=
    fun hv => mul_pos hv (inv_pos.2 hp)
  refine ⟨fun _ => (Real.sqrt l)⁻¹, hasDerivAt_const t _, ?_, ?_⟩
  · simp [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting, sineRadicandDividedByLowerEndpoint,
      sineAffineRadicand, sineLowerEndpoint, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, Function.update, realWithHeads_pow, Real.rpow_neg_one, l, R, sub_eq_add_neg]
    simpa [R, l, sub_eq_add_neg, mul_inv, mul_comm] using congrArg Inv.inv (hscale t)
  · filter_upwards [hF] with v hv
    simp [rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewritingWithOppositeSineEndpoint, rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting, sineRadicandDividedByLowerEndpoint,
      sineAffineRadicand, sineLowerEndpoint, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, Function.update, realWithHeads_pow, Real.rpow_neg_one, pow_defined_iff_real,
      Real.sqrt_ne_zero', intValue_real_two, intValue_real_neg_one, l, R, sub_eq_add_neg] at hv ⊢
    have hv' : 0 < R v := by
      rcases hv.2 with hn | hn
      · exact hn
      · have hs : Real.sqrt (R v) ≠ 0 := by
          rcases hn with h | h
          · exact h.ne'
          · exact h.1
        exact Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) hs.symm)
    have hpV := hroot v hv'
    exact ⟨⟨⟨Or.inl hp.ne', hpV.le⟩, Or.inl hpV⟩, hpos.le, Or.inl hpos⟩

/-- The opposite endpoint is strictly positive whenever the original selector allows a real source value. -/
theorem opposite_sine_endpoint_pos_of_written_selector {a b z : ℝ}
    (hd : a ^ 2 ≠ b ^ 2) (he : a + b ≤ 0) (hz : 0 ≤ a + b * Real.sin z) : 0 < a - b := by
  have hne : a - b ≠ 0 := by
    intro h
    exact hd (by rw [sub_eq_zero.mp h])
  have hu : a + b < 0 := lt_of_le_of_ne he (fun h => hd (by rw [eq_neg_of_add_eq_zero_left h, neg_sq]))
  by_contra! hl
  have hl' : a - b < 0 := lt_of_le_of_ne hl hne
  rcases le_total 0 b with hb | hb
  · have H := mul_le_mul_of_nonneg_left (Real.sin_le_one z) hb
    linarith
  · have H := mul_le_mul_of_nonpos_left (Real.neg_one_le_sin z) hb
    linarith

end OSR.Rubi
