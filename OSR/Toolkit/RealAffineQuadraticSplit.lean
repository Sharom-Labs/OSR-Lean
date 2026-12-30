module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Real power splitting with a common affine factor

A real power retains its sign on each component of its source domain.
The residual uses only positive bases and does not cut away any such
component. The sign belongs to the locally constant coefficient.
-/

namespace OSR.Toolkit.RealAffineQuadraticSplit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Polynomial division without an intercept denominator. The slope may
be nonzero even when the intercept vanishes. -/
theorem quadratic_factor {a b c d e : ℝ} (he : e ≠ 0)
    (h : c*d^2 - b*d*e + a*e^2 = 0) (x : ℝ) :
    a + b*x + c*x^2 = (d+e*x) * (c/e*x + (b*e-c*d)/e^2) := by
  field_simp
  linear_combination h

/-- The zero-slope case needs only the intercept and leaves a constant second factor. -/
theorem quadratic_factor_zero_slope {a c d : ℝ} (hd : d ≠ 0)
    (h : c*d^2 = 0) (x : ℝ) : a + c*x^2 = d * (a/d) := by
  have hc : c = 0 := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hd)
  rw [hc, zero_mul, add_zero, ← mul_div_assoc, mul_comm d a, mul_div_cancel_right₀ _ hd]

/-- The quotient by the positive residual is locally constant wherever the
original two powers have values. This includes either sign of each affine
factor and all integer orders on a negative source base. -/
theorem eventually_split {L S Q : ℝ → ℝ} {m p t : ℝ}
    (hL : ContinuousAt L t) (hQ : ContinuousAt Q t)
    (factor : ∀ v, Q v = L v * S v)
    (hm : PowerExtension.real.powDefined (L t) m)
    (hp : PowerExtension.real.powDefined (Q t) p) :
    ∃ K : ℝ, ∀ᶠ v in 𝓝 t,
      0 < |L v| ∧ 0 < |S v| ∧
      L v ^ m * Q v ^ p = K * (|L v| ^ (m+p) * |S v| ^ p) ∧
      L v ^ m * Q v ^ p / (|L v| ^ (m+p) * |S v| ^ p) = K := by
  obtain ⟨A, hA⟩ := eventually_rpow_eq_const_mul_abs_rpow hL ((real_pow_defined_iff _ _).1 hm)
  obtain ⟨B, hB⟩ := eventually_rpow_eq_const_mul_abs_rpow hQ ((real_pow_defined_iff _ _).1 hp)
  refine ⟨A*B, ?_⟩
  filter_upwards [hA, hB] with v ⟨hL0, hA⟩ ⟨hQ0, hB⟩
  have hS0 : S v ≠ 0 := right_ne_zero_of_mul (by rwa [← factor v])
  have u := abs_pos.2 hL0
  have w := abs_pos.2 hS0
  have target : 0 < |L v| ^ (m+p) * |S v| ^ p :=
    mul_pos (Real.rpow_pos_of_pos u _) (Real.rpow_pos_of_pos w _)
  have eq : L v ^ m * Q v ^ p = (A*B) * (|L v| ^ (m+p) * |S v| ^ p) := by
    rw [hB, hA, factor v, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.rpow_add u]
    ring
  exact ⟨u, w, eq, (div_eq_iff target.ne').2 eq⟩

/-- The nonintegrality of the witness order can also be used for the
printed selectors, which need not be encoded as additional guards. -/
theorem half_not_int (k : ℤ) : (1/2 : ℝ) ≠ k := by
  intro h
  have h' : ((2*k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h'' : 2*k = 1 := by exact_mod_cast h'
  omega

/-- Both written rewrites share a source neighborhood with negative
linear base of integer order and positive quadratic base. -/
theorem witness_neighborhood : ∀ᶠ x : ℝ in 𝓝 0, -1+x < 0 ∧ 0 < 1-x^2 := by
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hl : 0 < 1+x := by linarith [hx.1]
  have hr : 0 < 1-x := by linarith [hx.2]
  exact ⟨by linarith [hx.2], by nlinarith [mul_pos hl hr]⟩

/-- Select the applicable unnormalized affine cofactor. -/
theorem factorization (env : String → ℝ) (moving : Bool)
    (h : env "c"*(env "d")^2 + env "a"*(env "e")^2 = 0)
    (hg : if moving then env "e" ≠ 0 else env "e" = 0 ∧ env "d" ≠ 0) (x : ℝ) :
    env "a" + env "c"*x^2 = (env "d"+env "e"*x) *
      (if moving then env "c"*(env "e")⁻¹*(x + -1*(env "d"*(env "e")⁻¹))
      else env "a"*(env "d")⁻¹) := by
  cases moving
  · simp only [Bool.false_eq_true, if_false] at hg ⊢
    rw [hg.1] at h ⊢
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_mul] at h ⊢
    simpa only [div_eq_mul_inv] using quadratic_factor_zero_slope hg.2 h x
  · simp only [if_true] at hg ⊢
    have he := quadratic_factor (b := 0) hg (by simpa using h) x
    rw [show env "c"*(env "e")⁻¹*(x + -1*(env "d"*(env "e")⁻¹)) =
        env "c"/env "e"*x+(0*env "e"-env "c"*env "d")/(env "e")^2 by
      field_simp; ring]
    simpa using he

/-- Shared witness for the two printed quadratic-binomial formulas. -/
def witness (s : String) : ℝ :=
  if s = "d" ∨ s = "c" then -1 else if s = "m" then 0 else if s = "p" then 1/2 else 1

theorem zero_int : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by norm_num⟩
theorem two_int : ∃ k : ℤ, (2 : ℝ) = k := ⟨2, by norm_num⟩

end OSR.Toolkit.RealAffineQuadraticSplit
