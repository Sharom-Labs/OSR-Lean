module

public import OSR.RubiExtension.Toolkit.ConicIntegral
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import OSR.RubiExtension.Toolkit.RealPrimitiveGluing

@[expose] public section

/-! # Signed real conic pullback through zero -/

namespace OSR.RubiExtension.Toolkit

open Filter Set Polynomial
open scoped Topology

/-- A fixed primitive in `t=x²` gives opposite primitives on the two sides
of the real origin. Continuity of the source lets their constants be joined. -/
theorem real_signed_square_endpoint {k : ℝ} {A F source : ℝ → ℝ}
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (A t) t)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℝ), source x = (if x < 0 then -k else k) * x * A (x^2))
    (hc : ContinuousAt source 0) :
    let G (x : ℝ) := k/2 * F (x^2)
    ∃ L R : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => if t < 0 then -G t - L else if 0 < t then G t - R else 0) (source x) x := by
  intro G
  have hsquare : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t^2) 0 := continuousAt_id.pow 2
    simpa only [zero_pow two_ne_zero] using h.tendsto
  have hd : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt G (k*x*A (x^2)) x := by
    filter_upwards [hsquare.eventually hF] with x hx
    have hsq : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    exact HasDerivAt.congr_deriv
      (HasDerivAt.const_mul (k/2) (HasDerivAt.comp (h := fun t : ℝ => t^2) x hx hsq)) (by ring)
  refine RealPrimitiveGluing.exists_hasDerivAt_signed_join hd (he.mono fun x hx => ?_) hc
  rw [hx]
  split <;> ring

/-- A half-order at `f*x²` can leave a signed odd monomial multiplying a
conic differential after collection. If the source is continuous, a single
conic formula and opposite signs give a primitive through zero. The chart
is fixed before the two half-lines are joined. -/
theorem real_conic_signed_square_endpoint {p₀ p₁ p₂ k : ℝ} {Y source : ℝ → ℝ}
    (hdisc : p₁^2-4*p₀*p₂ ≠ 0) (hY : Y 0 ≠ 0)
    (hYd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Y t)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 (0 : ℝ)] fun t => p₀+p₁*t+p₂*t^2)
    (N D : Polynomial ℝ) (hD : D.eval 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℝ), source x =
      (if x < 0 then -k else k) * x * (N.eval (x^2)/D.eval (x^2)/Y (x^2)))
    (hc : ContinuousAt source 0) :
    ∃ (a b : ℝ) (F : ℝ → ℝ) (L R : ℝ), (0 : ℝ) ≠ a ∧ b^2 = p₀+p₁*a+p₂*a^2 ∧
      let G (x : ℝ) := k/2 * F ((Y (x^2)-b)/(x^2-a))
      ∀ᶠ x in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => if t < 0 then -G t - L else if 0 < t then G t - R else 0)
          (source x) x := by
  obtain ⟨a,b,F,ha,hb,hF⟩ := real_conic_rational_integral_near hdisc hY hYd hs N D hD
  obtain ⟨L,R,h⟩ := real_signed_square_endpoint hF he hc
  exact ⟨a,b,F,L,R,ha,hb,h⟩

end OSR.RubiExtension.Toolkit
