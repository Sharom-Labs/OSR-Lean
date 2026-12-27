module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.Semantics
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Where the radicands of square roots of trinomials are positive. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open Filter Topology

/-- A nonzero root of a locally nonnegative even quartic forces a repeated
root of the quadratic in x². Its discriminant then vanishes. -/
theorem quartic_trinomial_pos {a b c t : ℝ} (ha : a ≠ 0) (disc : b^2 + -4*a*c ≠ 0)
    (source : ∀ᶠ z in 𝓝 t, 0 ≤ a+b*z^2+c*z^4) : 0 < a+b*t^2+c*t^4 := by
  by_contra! neg
  have ht := le_antisymm neg source.self_of_nhds
  have localMin : IsLocalMin (fun z : ℝ=>a+b*z^2+c*z^4) t := by
    filter_upwards [source] with z h
    rwa [ht]
  have dh : HasDerivAt (fun z : ℝ=>a+b*z^2+c*z^4) (t*(2*b+4*c*t^2)) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul b |>.const_add a).add
      (((hasDerivAt_id' t).pow 4).const_mul c) using 1 ; ring
  rcases mul_eq_zero.mp (localMin.hasDerivAt_eq_zero dh) with h|h
  · subst t
    apply ha
    simpa using ht
  · apply disc
    linear_combination (b/2+c*t^2)*h - 4*c*ht

theorem e_ne_zero_and_quartic_trinomial_pos {a b c d e t:ℝ} (rel:c*d^2 + -(a*e^2)=0)
    (delta:c*d^2 + -(b*d*e) + a*e^2 ≠ 0) (disc:b^2 + -4*a*c ≠ 0)
    (guard:a≠0 ∨ b<0) (source:∀ᶠ z in 𝓝 t, 0 ≤ a+b*z^2+c*z^4) :
    e ≠ 0 ∧ 0 < a+b*t^2+c*t^4 := by
  have he : e ≠ 0 := by intro h; subst e; simp_all
  refine ⟨he,?_⟩
  by_cases ha : a=0
  · subst a
    have hb : b < 0 := guard.resolve_left (by simp)
    have hcd : c*d^2=0 := by simpa using rel
    have hd : d≠0 := by intro h; subst d; simp_all
    have hc : c=0 := (mul_eq_zero.mp hcd).resolve_right (pow_ne_zero _ hd)
    subst c
    have any : ∃ z:ℝ, z≠0 ∧ 0 ≤ b*z^2 := by
      have hset := source.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)
      by_cases h : t=0
      · subst t
        apply Filter.Eventually.exists (f:=𝓝[≠] (0:ℝ))
        filter_upwards [self_mem_nhdsWithin,hset] with z hz hpos
        exact ⟨hz,by simpa using hpos⟩
      · exact ⟨t,h,by simpa using source.self_of_nhds⟩
    obtain ⟨z,hz,hpos⟩ := any
    exact False.elim ((not_lt.mpr hpos) (mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hz)))
  · exact quartic_trinomial_pos ha disc source

theorem e_ne_zero_and_quartic_binomial_pos {a c d e t:ℝ} (rel:c*d^2 + -(a*e^2)=0)
    (nz:c*d^2+a*e^2≠0) (h:0≤a+c*t^4) : e≠0 ∧ 0<a+c*t^4 := by
  have non : a*e^2≠0 := by intro z; apply nz; linarith
  have ncd : c*d^2≠0 := by intro z; apply nz; linarith
  have ha := left_ne_zero_of_mul non
  have he : e≠0 := by intro z; simp [z] at non
  have hd : d≠0 := by intro z; simp [z] at ncd
  refine ⟨he,lt_of_le_of_ne h ?_⟩
  intro zero
  have val : a*(d^2+e^2*t^4)=0 := by
    linear_combination -(d^2)*zero - t^4*rel
  have hp : 0 < d^2+e^2*t^4 := by positivity
  exact (mul_ne_zero ha hp.ne') val

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem eventually_ne_zero_of_imp {K : Type*} [NontriviallyNormedField K] {P : Prop} {f : K → K} {t : K}
    (hf : ContinuousAt f t) (h : P → f t ≠ 0) : ∀ᶠ v in 𝓝 t, P → f v ≠ 0 := by
  by_cases hp : P
  · filter_upwards [hf.eventually_ne (h hp)] with v hv
    exact fun _ => hv
  · exact .of_forall fun _ impossible => (hp impossible).elim

theorem linear_pos_of_eventually_nonneg (d e t : ℝ) (he : e ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ d+e*x) : 0 < d+e*t := by
  refine lt_of_le_of_ne h.self_of_nhds ?_
  intro hz
  have hmin : IsLocalMin (fun x => d+e*x) t := by
    change ∀ᶠ x in 𝓝 t, d+e*t ≤ d+e*x
    rwa [← hz]
  have hder : HasDerivAt (fun x : ℝ => d+e*x) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add d
  exact he (hmin.hasDerivAt_eq_zero hder)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Two factors with a positive product and a positive sum are positive. -/
theorem both_pos_of_mul_pos_of_add_pos {p n : ℝ} (h : 0 < p * n) (hs : 0 < p + n) : 0 < p ∧ 0 < n := by
  rcases mul_pos_iff.1 h with h | h
  · exact h
  · linarith [h.1, h.2]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pos_of_sqrt_ne_zero {u : ℝ} (h : √u ≠ 0) : 0 < u :=
  Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg u) h.symm)

theorem quartic_factors_pos_and_sqrt_mul_eq {a b c x : ℝ} (hc : c < 0) (hd : 0 < b ^ 2 + -(4 * a * c))
    (h : 0 < a + b * x ^ 2 + c * x ^ 4) :
    0 < b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2 ∧
    0 < -b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2) ∧
    √(b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2) *
      √(-b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2)) =
      2 * √(-c) * √(a + b * x ^ 2 + c * x ^ 4) := by
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have e : (b + q + 2 * c * x ^ 2) * (-b + q + -(2 * c * x ^ 2)) =
      2 ^ 2 * (-c) * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination hq2
  have hc' : 0 < -c := by linarith
  obtain ⟨h1, h2⟩ := both_pos_of_mul_pos_of_add_pos (by rw [e]; positivity) (by linarith :
    0 < (b + q + 2 * c * x ^ 2) + (-b + q + -(2 * c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Off the cut, opposite imaginary signs prevent a wrap in the sum of arguments. -/
theorem arg_add_arg_mem_Ioo_of_im_mul_nonpos (x y : ℂ) (hx : x ∈ Complex.slitPlane) (hy : y ∈ Complex.slitPlane)
    (him : x.im * y.im ≤ 0) : x.arg + y.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
  have xpos := Complex.neg_pi_lt_arg x
  have ypos := Complex.neg_pi_lt_arg y
  have xlt := lt_of_le_of_ne (Complex.arg_le_pi x) (Complex.slitPlane_arg_ne_pi hx)
  have ylt := lt_of_le_of_ne (Complex.arg_le_pi y) (Complex.slitPlane_arg_ne_pi hy)
  have sign (w : ℂ) (hw : w ∈ Complex.slitPlane) (hi : w.im ≤ 0) : w.arg ≤ 0 := by
    rcases hi.lt_or_eq with h | h
    · exact (Complex.arg_neg_iff.mpr h).le
    · have hr : 0 < w.re := (Complex.mem_slitPlane_iff.mp hw).resolve_right (not_not_intro h)
      exact (Complex.arg_eq_zero_iff.mpr ⟨hr.le, h⟩).le
  rcases le_total 0 x.im with h | h
  · rcases h.eq_or_lt with h | h
    · have hz := sign x hx h.ge
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.le], by linarith⟩
    · have hy' := sign y hy (nonpos_of_mul_nonpos_right him h)
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.le], by linarith⟩
  · rcases h.lt_or_eq with h | h
    · have hy' := Complex.arg_nonneg_iff.mpr (nonneg_of_mul_nonpos_right him h)
      exact ⟨by linarith, by linarith [sign x hx h.le]⟩
    · have hz := sign x hx h.le
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.ge], by linarith⟩

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

theorem affine_radicand_pos {f g d e t : ℝ}
    (hne : e*f + -d*g ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ f+g*x) : 0 < f+g*t := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => f+g*x) t := by
    change ∀ᶠ x in 𝓝 t, f+g*t ≤ f+g*x
    simpa [hz] using hh
  have hder : HasDerivAt (fun x : ℝ => f+g*x) g t := by
    simpa using ((hasDerivAt_id t).const_mul g).const_add f
  have hg := hmin.hasDerivAt_eq_zero hder
  simp [hg] at hz
  simp [hg, hz] at hne

theorem quadratic_radicand_pos {a b c t : ℝ}
    (hne : b^2 + -(4*a)*c ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*x+c*x^2) :
    0 < a+b*t+c*t^2 := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => a+b*x+c*x^2) t := by
    change ∀ᶠ x in 𝓝 t, a+b*t+c*t^2 ≤ a+b*x+c*x^2
    simpa [hz] using hh
  have hd := hmin.hasDerivAt_eq_zero
    ((((hasDerivAt_id t).const_mul b).const_add a).add (((hasDerivAt_id t).pow 2).const_mul c))
  apply hne
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hd
  linear_combination (b + 2*c*t) * hd - 4*c*hz

end

end OSR.Toolkit
