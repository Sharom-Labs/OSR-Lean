module

public import OSR.FractionalPower.Toolkit
import OSR.FractionalPower.QuadraticToolkit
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

/-- An affine square-root radicand is regular at every interior real source point. -/
theorem euler_affine_radicand_pos_of_eventually {a b t : ℝ} (hb : b ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*x) : 0 < a+b*t := by
  apply lt_of_le_of_ne h.self_of_nhds
  intro hz
  let T (u : ℝ) := t-u/b
  have hT : ContinuousAt T 0 := by fun_prop
  have hh : ∀ᶠ u in 𝓝 (0 : ℝ), 0 ≤ a+b*T u :=
    hT.eventually (by simpa [T] using h)
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp hh
  have hε' : 0 < ε/2 := by positivity
  have hr := hh (y := ε/2) (show dist (ε/2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε']; linarith)
  have htr : a+b*T (ε/2) = -(ε/2) := by
    dsimp [T]; field_simp [hb]; linear_combination -2*hz
  rw [htr] at hr
  linarith

/-- A nonconstant affine radicand cannot map a complex neighborhood of a zero into the slit plane plus zero. -/
theorem euler_affine_radicand_slit_of_eventually {a b t : ℂ} (hb : b ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, a+b*x ∈ Complex.slitPlane ∨ a+b*x = 0) : a+b*t ∈ Complex.slitPlane := by
  refine h.self_of_nhds.resolve_right fun hz => ?_
  let T (u : ℝ) := t-(u : ℂ)/b
  have hT : ContinuousAt T 0 := by fun_prop
  have hh : ∀ᶠ u in 𝓝 (0 : ℝ), a+b*T u ∈ Complex.slitPlane ∨ a+b*T u = 0 :=
    hT.eventually (by simpa [T] using h)
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp hh
  have hε' : 0 < ε/2 := by positivity
  have hr := hh (y := ε/2) (show dist (ε/2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε']; linarith)
  have htr : a+b*T (ε/2) = ((-(ε/2) : ℝ) : ℂ) := by
    dsimp [T]; push_cast; field_simp [hb]; linear_combination 2*hz
  rw [htr] at hr
  rcases hr with hr | hr
  · rcases Complex.mem_slitPlane_iff.mp hr with hr | hr
    · simp only [Complex.ofReal_re] at hr
      linarith
    · exact hr (Complex.ofReal_im _)
  · have : -(ε/2) = 0 := by exact_mod_cast hr
    linarith

/-- Read the derivative of a differentiable square-root branch from its defining
square equation, independently of how the branch was selected. -/
theorem hasDerivAt_euler_affine_root {S : 𝕜 → 𝕜} {a b t : 𝕜}
    (hs : DifferentiableAt 𝕜 S t) (h0 : S t ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, S x^2 = a+b*x) : HasDerivAt S (b/(2*S t)) t := by
  have ha : HasDerivAt (fun x => a+b*x) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hh := (hs.hasDerivAt.fun_pow 2).unique (ha.congr_of_eventuallyEq h)
  apply hs.hasDerivAt.congr_deriv
  apply (eq_div_iff (mul_ne_zero two_ne_zero h0)).2
  simpa [mul_comm, mul_left_comm, mul_assoc] using hh

/-- Pull back a primitive by the square-root variable without splitting either power. -/
theorem hasDerivAt_euler_affine_root_pullback {S J B : 𝕜 → 𝕜} {b t v : 𝕜}
    (hb : b ≠ 0) (hS0 : S t ≠ 0) (hS : HasDerivAt S (b/(2*S t)) t)
    (hJ : HasDerivAt J (S t*B (S t)*v) (S t)) :
    HasDerivAt (fun x => (2/b)*J (S x)) (B (S t)*v) t := by
  apply ((hJ.comp t hS).const_mul (2/b)).congr_deriv
  field_simp [hb, hS0]

omit [CharZero 𝕜] in
/-- Lower the weight order when the quadratic has nonzero leading coefficient
and the order is not resonant. The assumed derivative of the second factor
is zero; its expression and branch do not change in the residual. -/
theorem hasDerivAt_euler_stationary_lower {Y : 𝕜 → 𝕜} {g h i m t : 𝕜}
    (K : PowerDerivativeLaws I P) (hd : 2*i*(2*m+1) ≠ 0)
    (hW : P.powDefined (g+h*t+i*t^2) m) (hY : HasDerivAt Y 0 t) :
    HasDerivAt (fun x => (h+2*i*x)*(P.pow (g+h*x+i*x^2) m*Y x)/(2*i*(2*m+1)))
      (P.pow (g+h*t+i*t^2) m * Y t - m*(4*i*g-h^2)/(2*i*(2*m+1)) *
        (P.pow (g+h*t+i*t^2) (m-1)*Y t)) t := by
  have dW := K.hasDerivAt_comp_div (f := fun x => g+h*x+i*x^2) hW (hasDerivAt_trinomial g h i t)
  have dH : HasDerivAt (fun x => h+2*i*x) (2*i) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2*i)).const_add h
  apply ((dH.fun_mul (dW.fun_mul hY)).div_const _).congr_deriv
  rw [K.pow_sub_one m (K.ne_zero _ _ hW)]
  generalize heq : 2*i*(2*m+1) = denom at hd ⊢
  field_simp [K.ne_zero _ _ hW, hd]
  subst denom
  ring

omit [CharZero 𝕜] in
/-- Raise the weight order when the weight discriminant is nonzero and the
exponent can be raised. This also handles a nonconstant affine weight. -/
theorem hasDerivAt_euler_stationary_raise {Y : 𝕜 → 𝕜} {g h i m t : 𝕜}
    (K : PowerDerivativeLaws I P) (hd : (m+1)*(4*i*g-h^2) ≠ 0)
    (hW : P.powDefined (g+h*t+i*t^2) m) (hY : HasDerivAt Y 0 t) :
    HasDerivAt (fun x => -(h+2*i*x)*(P.pow (g+h*x+i*x^2) (m+1)*Y x)/((m+1)*(4*i*g-h^2)))
      (P.pow (g+h*t+i*t^2) m * Y t - (2*i*(2*m+3))/((m+1)*(4*i*g-h^2)) *
        (P.pow (g+h*t+i*t^2) (m+1)*Y t)) t := by
  have dW := K.hasDerivAt_comp_div (f := fun x => g+h*x+i*x^2) (K.defined_add_one hW) (hasDerivAt_trinomial g h i t)
  have dH : HasDerivAt (fun x => h+2*i*x) (2*i) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2*i)).const_add h
  apply ((dH.neg.fun_mul (dW.fun_mul hY)).div_const _).congr_deriv
  simp only [K.pow_add_one m (K.ne_zero _ _ hW)]
  simp only [Pi.neg_apply]
  generalize heq : (m+1)*(4*i*g-h^2) = denom at hd ⊢
  field_simp [K.ne_zero _ _ hW, hd]
  subst denom
  ring

/-- At a repeated weight root and order `-1/2`, multiplication by the
logarithm produces the primitive without combining branches of powers. -/
theorem hasDerivAt_euler_stationary_repeated_weight {Y : 𝕜 → 𝕜} {g h i m t : 𝕜}
    (K : PowerDerivativeLaws I P) (hi : i ≠ 0) (hD : 4*i*g-h^2 = 0) (hm : 2*m+1 = 0)
    (hW : P.powDefined (g+h*t+i*t^2) m) (hY : HasDerivAt Y 0 t)
    (hlog : HasDerivAt I.ln (g+h*t+i*t^2)⁻¹ (g+h*t+i*t^2)) :
    HasDerivAt (fun x => (x+h/(2*i))*(P.pow (g+h*x+i*x^2) m*Y x)*I.ln (g+h*x+i*x^2)/2)
      (P.pow (g+h*t+i*t^2) m*Y t) t := by
  let z := -h/(2*i)
  let W (x : 𝕜) := g+h*x+i*x^2
  have hWc (x : 𝕜) : W x = i*(x-z)^2 :=
    euler_weight_eq_centered_square hi (by linear_combination -hD) (mul_comm _ _) (mul_comm _ _)
  have hw0 : W t ≠ 0 := K.ne_zero _ _ hW
  have hz : t-z ≠ 0 := fun he => hw0 (by rw [hWc,he]; simp)
  have dM : HasDerivAt (fun x => P.pow (W x) m * Y x) (2*m*(P.pow (W t) m * Y t)/(t-z)) t := by
    have hw := hW
    change P.powDefined (W t) m at hw
    rw [hWc] at hw
    have dp := hasDerivAt_centered_square_power K hw
    rw [← hWc] at dp
    have dq := dp.congr_of_eventuallyEq (.of_forall fun x => congrArg (fun w => P.pow w m) (hWc x))
    exact (dq.fun_mul hY).congr_deriv (by ring)
  have dW : HasDerivAt W (2*i*(t-z)) t := by
    apply (((((hasDerivAt_id' t).sub_const z).fun_pow 2).const_mul i).congr_of_eventuallyEq (.of_forall hWc)).congr_deriv
    simp; ring
  have dlog : HasDerivAt (fun x => I.ln (W x)) (2/(t-z)) t := by
    apply (hlog.comp t dW).congr_deriv
    change (W t)⁻¹ * (2*i*(t-z)) = _
    rw [hWc]
    field_simp [hi,hz]
  apply (hasDerivAt_centered_weight_log_primitive hz dM hm dlog).congr_of_eventuallyEq
  exact .of_forall fun x => by simp [z, W, sub_eq_add_neg, neg_div]

end OSR.Toolkit
