module

public import OSR.FractionalPower.Toolkit
import OSR.Toolkit.ClippedAffineBranches

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Differentiate the repeated quadratic without splitting its power across factors. -/
theorem hasDerivAt_centered_square_power (K : PowerDerivativeLaws I P) {k z t m : 𝕜}
    (h : P.powDefined (k*(t-z)^2) m) :
    HasDerivAt (fun x => P.pow (k*(x-z)^2) m) (2*m*P.pow (k*(t-z)^2) m/(t-z)) t := by
  have h0 := K.ne_zero _ _ h
  have hz : t-z ≠ 0 := fun e => h0 (by simp [e])
  have hk : k ≠ 0 := fun e => h0 (by simp [e])
  have dQ := (((hasDerivAt_id' t).sub_const z).fun_pow 2).const_mul k
  refine (K.hasDerivAt_comp_div (f := fun x => k*(x-z)^2) h dQ).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [hk, hz]

omit [CharZero 𝕜] in
/-- The weighted boundary term gives a primitive away from its resonant order. -/
theorem hasDerivAt_centered_weight_primitive {M : 𝕜 → 𝕜} {m z t : 𝕜} (hz : t-z ≠ 0)
    (hM : HasDerivAt M (2*m*M t/(t-z)) t) (horder : 2*m+1 ≠ 0) :
    HasDerivAt (fun v => (v-z)*M v / (2*m+1)) (M t) t := by
  apply ((((hasDerivAt_id' t).sub_const z).fun_mul hM).div_const (2*m+1)).congr_deriv
  field_simp [hz, horder]
  ring

/-- At the resonant order the same primitive comes from a logarithm with slope `2/(t-z)`. -/
theorem hasDerivAt_centered_weight_log_primitive {M L : 𝕜 → 𝕜} {m z t : 𝕜} (hz : t-z ≠ 0)
    (hM : HasDerivAt M (2*m*M t/(t-z)) t) (horder : 2*m+1 = 0)
    (hL : HasDerivAt L (2/(t-z)) t) :
    HasDerivAt (fun v => (v-z)*M v*L v/2) (M t) t := by
  have h : 2*m = -1 := eq_neg_of_add_eq_zero_left horder
  rw [h] at hM
  apply (((((hasDerivAt_id' t).sub_const z).fun_mul hM).fun_mul hL).div_const 2).congr_deriv
  field_simp [hz]
  ring

/-- Proportionality of the source quadratics transports square completion to the weight. -/
theorem euler_weight_eq_centered_square {a b c g h i x : 𝕜} (hc : c ≠ 0)
    (hD : b^2 - 4*a*c = 0) (hg : c*g = a*i) (hh : c*h = b*i) :
    g+h*x+i*x^2 = i*(x-(-b/(2*c)))^2 := by
  field_simp [hc]
  linear_combination 4*c*hg + 4*c*x*hh - i*hD

omit [CharZero 𝕜] in

/-- The residual uses the logarithmic derivative of the source coordinate;
its coefficient vanishes on the stationary chart without any division by the slope. -/
theorem hasDerivAt_euler_weighted_parts {A Y J : 𝕜 → 𝕜} {M n u z t : 𝕜}
    (K : PowerDerivativeLaws I P) (hA : HasDerivAt A M t) (hy : P.powDefined (Y t) n)
    (hY : HasDerivAt Y ((Y t-u)/(t-z)) t)
    (hJ : HasDerivAt J (A t*(n*P.pow (Y t) (n-1))*((Y t-u)/(t-z))) t) :
    HasDerivAt (fun v => A v*P.pow (Y v) n - J v) (M*P.pow (Y t) n) t := by
  have hd := K.hasDerivAt_comp_div (f := Y) hy hY
  have hy0 := K.ne_zero _ _ hy
  rw [K.pow_sub_one n hy0] at hJ
  apply ((hA.fun_mul hd).fun_sub hJ).congr_deriv
  field_simp [hy0]
  ring

/-- The repeated real square-root coordinate has the written slope away from the root. -/
theorem hasDerivAt_euler_repeated_real {a b c d e f t : ℝ} (hc : 0 < c)
    (hD : b^2 - 4*a*c = 0) (ht : t - (-b/(2*c)) ≠ 0) :
    let z := -b/(2*c)
    let Y := fun v : ℝ => d+e*v+f*Real.sqrt (a+b*v+c*v^2)
    HasDerivAt Y ((Y t-(d+e*z))/(t-z)) t := by
  dsimp only
  let z := -b/(2*c)
  let Y := fun v : ℝ => d+e*v+f*Real.sqrt (a+b*v+c*v^2)
  have hY (x : ℝ) : Y x = d+e*x+f*Real.sqrt c*|x-z| := by
    dsimp [Y, z]; rw [sqrt_quadratic_at_repeated_root hc hD]; ring
  have hl (q : ℝ) (hq : ∀ᶠ x in 𝓝 t, f*Real.sqrt c*|x-z| = q*(x-z)) :
      HasDerivAt Y ((Y t-(d+e*z))/(t-z)) t := by
    have ht' := hq.self_of_nhds
    have heq : Y =ᶠ[𝓝 t] (fun x => d+e*x+q*(x-z)) := by
      filter_upwards [hq] with x hx
      simp only [hY, hx]
    apply (((((hasDerivAt_id' t).const_mul e).const_add d).fun_add
      (((hasDerivAt_id' t).sub_const z).const_mul q)).congr_of_eventuallyEq heq).congr_deriv
    rw [hY, ht']
    field_simp [show t-z ≠ 0 from ht]
    ring
  rcases lt_or_gt_of_ne (sub_ne_zero.mp ht) with h | h
  · apply hl (-(f*Real.sqrt c))
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [abs_of_neg (sub_neg.mpr hx)]; ring
  · apply hl (f*Real.sqrt c)
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [abs_of_pos (sub_pos.mpr hx)]

end OSR.Toolkit
