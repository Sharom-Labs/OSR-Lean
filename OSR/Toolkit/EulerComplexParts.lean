module

public import OSR.Interp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace OSR.Toolkit

open OSR Filter Topology

/-- A nonconstant repeated quadratic cannot stay off the nonzero cut near its root. -/
theorem repeated_quadratic_slit_of_eventually {a b c t : ℂ} (hc : c ≠ 0)
    (hD : b^2 - 4*a*c = 0)
    (hQ : ∀ᶠ v in 𝓝 t, a+b*v+c*v^2 ∈ Complex.slitPlane ∨ a+b*v+c*v^2 = 0) :
    a+b*t+c*t^2 ∈ Complex.slitPlane := by
  let z := -b / (2*c)
  have hf (v : ℂ) : a+b*v+c*v^2 = c*(v-z)^2 := by
    dsimp [z]; field_simp [hc]; linear_combination -hD
  rcases hQ.self_of_nhds with ht | ht
  · exact ht
  have he : t = z := by
    rw [hf] at ht
    apply sub_eq_zero.mp
    by_contra hz
    exact mul_ne_zero hc (pow_ne_zero 2 hz) ht
  let w := ComplexFunctions.sqrt (-1/c)
  have hw : c*w^2 = -1 := by
    change c * ((-1/c : ℂ) ^ ((2 : ℂ)⁻¹))^2 = _
    rw [Complex.cpow_ofNat_inv_pow]; field_simp
  have hd : ContinuousAt (fun u : ℝ => z + (u : ℂ)*w) 0 := by fun_prop
  have h : ∀ᶠ u : ℝ in 𝓝 0,
      a+b*(z+(u : ℂ)*w)+c*(z+(u : ℂ)*w)^2 ∈ Complex.slitPlane ∨
      a+b*(z+(u : ℂ)*w)+c*(z+(u : ℂ)*w)^2 = 0 :=
    hd.eventually (by simpa [he] using hQ)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff.mp h
  have hp : 0 < ε/2 := by positivity
  have hmem := hB (y := ε/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; linarith)
  have hfix : a+b*(z+((ε/2 : ℝ) : ℂ)*w)+c*(z+((ε/2 : ℝ) : ℂ)*w)^2 = ((-(ε/2)^2 : ℝ) : ℂ) := by
    rw [hf, add_sub_cancel_left, mul_pow, mul_left_comm, hw]
    push_cast
    ring
  rw [hfix] at hmem
  exfalso
  rcases hmem with hp' | hp'
  · rcases Complex.mem_slitPlane_iff.mp hp' with hpos | him
    · simp only [Complex.ofReal_re] at hpos
      nlinarith
    · exact him (Complex.ofReal_im _)
  · have hn : (-(ε/2)^2 : ℝ) = 0 := by exact_mod_cast hp'
    nlinarith

/-- The derivative of the repeated-root Euler coordinate is either zero or
`2e` on the local principal square-root chart. There is no cut continuation. -/
theorem hasDerivAt_euler_repeated_complex {a b c d e f t : ℂ}
    (hc : c ≠ 0) (hD : b^2 - 4*a*c = 0) (hbal : e^2 = c*f^2)
    (hcut : a+b*t+c*t^2 ∈ Complex.slitPlane) :
    let z := -b / (2*c)
    let Y := fun x : ℂ => d+e*x+f*ComplexFunctions.sqrt (a+b*x+c*x^2)
    ∃ s, HasDerivAt Y s t ∧ Y t - (d+e*z) = s*(t-z) ∧ (s=0 ∨ s=2*e) := by
  dsimp only
  let z := -b / (2*c)
  let Q (v : ℂ) := a+b*v+c*v^2
  let S (v : ℂ) := ComplexFunctions.sqrt (Q v)
  have hQ (v : ℂ) : Q v = c*(v-z)^2 := by
    dsimp [Q, z]; field_simp [hc]; linear_combination -hD
  have hz : t-z ≠ 0 := fun h => Complex.slitPlane_ne_zero hcut (by change Q t = 0; rw [hQ, h]; simp)
  have hs (v : ℂ) : S v ^ 2 = Q v := Complex.cpow_ofNat_inv_pow (Q v) 2
  have hS0 : S t ≠ 0 := fun h => Complex.slitPlane_ne_zero hcut (by change Q t = 0; rw [← hs, h]; simp)
  have dQ : HasDerivAt Q (2*c*(t-z)) t := by
    have h := ((((hasDerivAt_id' t).sub_const z).fun_pow 2).const_mul c)
    refine (h.congr_deriv (by simp; ring)).congr_of_eventuallyEq (.of_forall hQ)
  have dS : DifferentiableAt ℂ S t := by
    have h := dQ.differentiableAt.cpow_const (c := (2 : ℂ)⁻¹) hcut
    simpa only [S, ComplexFunctions.sqrt, one_div] using h
  have hds := (dS.hasDerivAt.fun_pow 2).unique (dQ.congr_of_eventuallyEq (.of_forall hs))
  have hStep : deriv S t = S t / (t-z) := by
    have hst := hs t
    rw [hQ] at hst
    have hm : 2*S t * deriv S t = 2*c*(t-z) := by simpa using hds
    apply (eq_div_iff hz).2
    apply (mul_right_inj' (show 2*S t ≠ 0 from mul_ne_zero two_ne_zero hS0)).mp
    calc
      2*S t * (deriv S t * (t-z)) = 2*c*(t-z)^2 := by rw [← mul_assoc, hm]; ring
      _ = 2*S t * S t := by rw [mul_assoc, ← hst]; ring
  let q := f * (S t / (t-z))
  have hq : q^2 = e^2 := by
    dsimp [q]
    rw [mul_pow, div_pow, hs, hQ, mul_div_cancel_right₀ _ (pow_ne_zero _ hz), mul_comm, ← hbal]
  refine ⟨e+q, ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id' t).const_mul e).const_add d).fun_add (dS.hasDerivAt.const_mul f)
    simpa [S, Q, q, hStep] using h
  · change d+e*t+f*S t - (d+e*z) = (e+q)*(t-z)
    dsimp [q]; field_simp; ring
  · have h : (e+q)*(e+q-2*e) = 0 := by linear_combination hq
    exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp

/-- Integration by parts on a differentiable Euler chart. -/
theorem hasDerivAt_euler_complex_parts {F J Y : ℂ → ℂ} {e r u t s F' : ℂ}
    (_he : e ≠ 0) (hY : HasDerivAt Y s t) (hvalue : Y t - u = s*(t-r))
    (hs : s = 0 ∨ s = 2*e) (hF : HasDerivAt F F' (Y t))
    (hJ : HasDerivAt J ((Y t-u)*F') (Y t)) :
    HasDerivAt (fun x => (x-r)*F (Y x) - (2*e)⁻¹ * J (Y x)) (F (Y t)) t := by
  have h := (((hasDerivAt_id' t).sub_const r).fun_mul (hF.comp t hY)).fun_sub
    ((hJ.comp t hY).const_mul ((2*e)⁻¹))
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, hvalue, one_mul]
  rcases hs with hs | hs
  · rw [hs]; ring
  · rw [hs]; field_simp [_he]; ring

end OSR.Toolkit
