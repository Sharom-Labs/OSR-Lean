module

public import OSR.Toolkit.AnalyticReductionsWithRetainedCuts
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Flattening a nested power of a scaled secant or cosecant

The quotient keeps the phase of the original nested power. The replacement
power is defined either because its order is integral or because a nonintegral
inner order already forces the base off the cut.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The nested and flattened powers have the same logarithmic derivative. -/
theorem nested_power_ratio_hasDerivAt {E : HeadInterpretation ℂ} {U : ℂ → ℂ} {a p m t : ℂ}
    (hU : DifferentiableAt ℂ U t) (hInner : (PowerExtension.complexWithHeads E).powDefined (U t) p)
    (hOuter : (PowerExtension.complexWithHeads E).powDefined (a * (PowerExtension.complexWithHeads E).pow (U t) p) m)
    (hFlat : (PowerExtension.complexWithHeads E).powDefined (U t) (m * p)) :
    let P := PowerExtension.complexWithHeads E
    HasDerivAt (fun x => P.pow (a * P.pow (U x) p) m * (P.pow (U x) (m * p))⁻¹) 0 t := by
  let L := InterpretationLaws.complexWithHeads E
  have s := HasLogarithmicDerivativeAt.of_deriv hU.hasDerivAt (L.pow.ne_zero _ _ hInner)
  have a0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hOuter)
  have h := (HasLogarithmicDerivativeAt.const a0 t).mul (s.pow L hInner)
  exact L.hasDerivAt_pow_div_pow_eq_zero h s hOuter hFlat (by ring)

theorem differentiableAt_scaled_secant {a e f t : ℂ} (h : Complex.cos (e + f * t) ≠ 0) :
    DifferentiableAt ℂ (fun x => a * ComplexFunctions.sec (e + f * x)) t := by
  have hd := ((hasDerivAt_id' t).const_mul f).const_add e
  simpa only [ComplexFunctions.sec, one_div, Function.comp_apply] using
    ((((Complex.hasDerivAt_cos _).comp t hd).fun_inv h).const_mul a).differentiableAt

theorem differentiableAt_scaled_cosecant {a e f t : ℂ} (h : Complex.sin (e + f * t) ≠ 0) :
    DifferentiableAt ℂ (fun x => a * ComplexFunctions.csc (e + f * x)) t := by
  have hd := ((hasDerivAt_id' t).const_mul f).const_add e
  simpa only [ComplexFunctions.csc, one_div, Function.comp_apply] using
    ((((Complex.hasDerivAt_sin _).comp t hd).fun_inv h).const_mul a).differentiableAt

theorem flattened_power_cancel {u v w z : ℂ} (hv : v ≠ 0) :
    (u * v⁻¹) * (w * v * z) = w * u * z := by
  field_simp

theorem flattened_power_cancel_single {u v z : ℂ} (hv : v ≠ 0) :
    (u * v⁻¹) * (v * z) = u * z := by
  rw [mul_assoc, inv_mul_cancel_left₀ hv]

macro "flatten_reciprocal_trig" r:ident old:ident heads:ident s:term:max a:term:max m:term:max trig:term:max : tactic => `(tactic| (
  refine ⟨by simp [AllHeadsHaveMeaning, $heads:ident], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env tC x hN => ?_
  have hF := hN.self_of_nhds
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [$r:ident] at tC hF ⊢
  slope_values [$old:ident] at hF ⊢
  let U := fun x : ℂ => env ($s) * ($trig : ℂ → ℂ) (env "e" + env "f" * x)
  have hu : P.powDefined (U x) (env "p") := by
    first | exact hF.1.1.2 | exact hF.1.2.1.2
  have hout : P.powDefined (env ($a) * P.pow (U x) (env "p")) (env ($m)) := by
    first | exact hF.1.2 | exact hF.1.2.2
  have hp := complex_power_defined_of_nonintegral_or_integral hu tC
  have h0 := L.pow_ne hp
  have hDeriv : DifferentiableAt ℂ U x := by
    first
    | exact differentiableAt_scaled_secant (by first | exact hF.1.1.1 | exact hF.1.2.1.1)
    | exact differentiableAt_scaled_cosecant (by first | exact hF.1.1.1 | exact hF.1.2.1.1)
  have hr := nested_power_ratio_hasDerivAt hDeriv hu hout hp
  refine ⟨?_, ?_, hr, ?_⟩
  · first
    | exact ⟨⟨hF.1.1.1, hp⟩, hF.2⟩
    | exact ⟨⟨hF.1.1, hF.1.2.1.1, hp⟩, hF.2⟩
  · first
    | exact ⟨hF.1, ⟨hF.1.1.1, hp⟩, h0⟩
    | exact ⟨hF.1.2, ⟨hF.1.2.1.1, hp⟩, h0⟩
  · first | exact flattened_power_cancel h0 | exact flattened_power_cancel_single h0))

/-- The squared reciprocal is positive at the sample, so lies off the cut nearby. -/
theorem reciprocal_trig_square_sample_near :
    ∀ᶠ x : ℂ in 𝓝 0,
      0 < (ComplexFunctions.sec ((Real.pi : ℂ) / 4 + x) ^ 2).re ∧
      0 < (ComplexFunctions.csc ((Real.pi : ℂ) / 4 + x) ^ 2).re := by
  let a := (Real.pi : ℂ) / 4
  have hp : 0 < Real.sqrt 2 / 2 := by positivity
  have hs : Complex.sin (a + 1 * 0) ≠ 0 := by
    rw [mul_zero, add_zero, reciprocal_sample_sin]
    exact_mod_cast hp.ne'
  have hc : Complex.cos (a + 1 * 0) ≠ 0 := by
    rw [mul_zero, add_zero, reciprocal_sample_cos]
    exact_mod_cast hp.ne'
  have hsec := (differentiableAt_scaled_secant (a := 1) hc).continuousAt
  have hcsc := (differentiableAt_scaled_cosecant (a := 1) hs).continuousAt
  simp only [one_mul] at hsec hcsc
  apply Filter.Eventually.and
  · apply continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp (hsec.pow 2))
    simp only [a, Function.comp_apply, Pi.pow_apply, add_zero, reciprocal_sample_sec, ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  · apply continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp (hcsc.pow 2))
    simp only [a, Function.comp_apply, Pi.pow_apply, add_zero, reciprocal_sample_csc, ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity

/-- Definedness facts for the sample, including the fractional outer power. -/
theorem flattened_reciprocal_trig_sample_near :
    ∀ᶠ x : ℂ in 𝓝 0, let t := (Real.pi : ℂ) / 4 + x
      Complex.sin t ≠ 0 ∧ Complex.cos t ≠ 0 ∧ ComplexFunctions.sec t ≠ 0 ∧
      ComplexFunctions.csc t ≠ 0 ∧ 1 + ComplexFunctions.sec t ≠ 0 ∧ 1 + ComplexFunctions.csc t ≠ 0 ∧
      0 < (ComplexFunctions.sec t ^ 2).re ∧ 0 < (ComplexFunctions.csc t ^ 2).re := by
  filter_upwards [reciprocal_trig_sample_near, reciprocal_trig_square_sample_near] with x
    ⟨hs, hc, _, _, hsec, hcsc, _, _, h1sec, h1csc, _⟩ ⟨hsec2, hcsc2⟩
  exact ⟨hs, hc, hsec, hcsc, h1sec, h1csc, hsec2, hcsc2⟩

theorem flattened_reciprocal_trig_sample_on_cut : let t := (Real.pi : ℂ) / 4
    (0 ≤ (ComplexFunctions.sec t).re ∧ (ComplexFunctions.sec t).im = 0) ∧
    (0 ≤ (ComplexFunctions.csc t).re ∧ (ComplexFunctions.csc t).im = 0) := by
  dsimp only
  constructor <;> norm_num [reciprocal_sample_sec, reciprocal_sample_csc]

/-- At `x = 0`, the relevant scaled reciprocal trigonometric function is negative. -/
noncomputable def flattenedReciprocalTrigEnv (extra : Bool) : String → ℂ
  | "e" => (Real.pi : ℂ) / 4
  | "p" => 2
  | "m" => if extra then 1 else 1 / 2
  | "n" => 1 / 2
  | "b" => if extra then 1 else -1
  | "d" => -1
  | _ => 1

end OSR.Toolkit
