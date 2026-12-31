module

public import OSR.RubiExtension.Toolkit.ComplexThreeBinomials
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.RubiExtension.Toolkit.ConicIntegral
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions

@[expose] public section

/-! # Odd square pullback at the regular two-radical origin -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial

private theorem odd_two_radical_endpoint {K : Type} [RCLike K]
    (a b c d : K) (j p q : ℤ) (hj : 0 ≤ j) (ha : a ≠ 0) (hc : c ≠ 0)
    {Y G : K → K}
    (hG : ∀ᶠ t in 𝓝 0, G t = (a+b*t)^(p+1)*(c+d*t)^(q+1)/Y t)
    (terminal : ∀ (N D : Polynomial K), D.eval 0 ≠ 0 →
      ∃ H : K → K, ∀ᶠ t in 𝓝 0, HasDerivAt H (N.eval t/D.eval t/Y t) t) :
    ∃ F : K → K, ∀ᶠ x in 𝓝 (0 : K), HasDerivAt F (x^(2*j+1)*G (x^2)) x := by
  have hu : RationalGerm (0 : K) (fun t => a+b*t) := by
    exact (RationalGerm.constant a).add (by simpa only [pow_one] using (RationalGerm.pow (x := (0 : K)) 1).const_mul b)
  have hv : RationalGerm (0 : K) (fun t => c+d*t) := by
    exact (RationalGerm.constant c).add (by simpa only [pow_one] using (RationalGerm.pow (x := (0 : K)) 1).const_mul d)
  have hj' : RationalGerm (0 : K) (fun t : K => t^j) := by
    simpa only [pow_one] using (RationalGerm.pow (x := (0 : K)) 1).zpow j (fun h => (h.not_ge hj).elim)
  obtain ⟨N,D,hD,hR⟩ := hj'.mul ((hu.zpow (p+1) (fun _ => by simpa using ha)).mul
    (hv.zpow (q+1) (fun _ => by simpa using hc)))
  obtain ⟨H,hH⟩ := terminal N D hD
  have he : ∀ᶠ t in 𝓝 (0 : K), HasDerivAt H (t^j*G t) t := by
    filter_upwards [hG,hR,hH] with t hGt hRt hHt
    exact hHt.congr_deriv (by rw [← hRt,hGt,mul_div_assoc])
  have hlim : Tendsto (fun x : K => x^2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow (M := K) 2).continuousAt (x := (0 : K)).tendsto
  refine ⟨fun t => (2 : K)⁻¹*H (t^2),?_⟩
  filter_upwards [hlim.eventually he] with x hx
  exact square_pullback_odd j hx

/-- The odd two-radical origin uses a conic in `t=x²`. The primitive
uses one fixed secant germ, including at zero, not an elliptic endpoint. -/
theorem real_two_radical_odd_near_zero (a b c d : ℝ) (j p q : ℤ) (hj : 0 ≤ j)
    (ha : 0 < a) (hc : 0 < c) (hgap : a*d ≠ b*c) :
    ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F
      (x^(2*j+1)*((a+b*x^2)^((1/2 : ℝ)+(p : ℝ))*(c+d*x^2)^((1/2 : ℝ)+(q : ℝ)))) x := by
  let U (t : ℝ) := a+b*t
  let V (t : ℝ) := c+d*t
  let Y (t : ℝ) := Real.sqrt (U t)*Real.sqrt (V t)
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < U t := by
    apply continuousAt_const.eventually_lt (show ContinuousAt U 0 by dsimp [U]; fun_prop)
    simpa [U] using ha
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < V t := by
    apply continuousAt_const.eventually_lt (show ContinuousAt V 0 by dsimp [V]; fun_prop)
    simpa [V] using hc
  have hY : Y 0 ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hu.self_of_nhds).ne' (Real.sqrt_pos.mpr hv.self_of_nhds).ne'
  have hYd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Y t := by
    filter_upwards [hu,hv] with t ht hs
    exact ((Real.hasDerivAt_sqrt ht.ne').differentiableAt.comp t (by dsimp [U]; fun_prop)).mul
      ((Real.hasDerivAt_sqrt hs.ne').differentiableAt.comp t (by dsimp [V]; fun_prop))
  have hYs : ∀ᶠ t in 𝓝 (0 : ℝ), Y t^2 = U t*V t := by
    filter_upwards [hu,hv] with t ht hs
    simp only [Y,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hs.le]
  refine odd_two_radical_endpoint a b c d j p q hj ha.ne' hc.ne' (Y := Y)
    (G := fun t => (U t)^((1/2 : ℝ)+(p : ℝ))*(V t)^((1/2 : ℝ)+(q : ℝ))) ?_ ?_
  · filter_upwards [hu,hv] with t ht hs
    change (U t)^((1/2 : ℝ)+(p : ℝ))*(V t)^((1/2 : ℝ)+(q : ℝ)) = _
    rw [real_half_order ht,real_half_order hs,div_mul_div_comm]
  · intro N D hD
    have hd : (a*d+b*c)^2-4*(a*c)*(b*d) ≠ 0 := by
      rw [show (a*d+b*c)^2-4*(a*c)*(b*d) = (a*d-b*c)^2 by ring]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hgap)
    have hQ : ∀ᶠ t in 𝓝 (0 : ℝ), Y t^2 = a*c+(a*d+b*c)*t+b*d*t^2 :=
      hYs.mono fun t ht => by rw [ht]; dsimp [U,V]; ring
    obtain ⟨s,z,H,_,_,hH⟩ := real_conic_rational_integral_near hd hY hYd hQ N D hD
    exact ⟨_,hH⟩

/-- Complex odd endpoint: retain the principal square root of each
source base, and use the same conic degree reduction on that sheet. -/
theorem complex_two_radical_odd_near_zero (a b c d : ℂ) (j p q : ℤ) (hj : 0 ≤ j)
    (ha : a ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) (hgap : a*d ≠ b*c) :
    ∃ F : ℂ → ℂ, ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt F
      (x^(2*j+1)*((a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*(c+d*x^2)^((1/2 : ℂ)+(q : ℂ)))) x := by
  let U (t : ℂ) := a+b*t
  let V (t : ℂ) := c+d*t
  let Y (t : ℂ) := ComplexFunctions.sqrt (U t)*ComplexFunctions.sqrt (V t)
  have du (t : ℂ) : HasStrictDerivAt U b t := by
    simpa only [U,id_eq,add_comm,mul_one] using ((hasStrictDerivAt_id t).const_mul b).add_const a
  have dv (t : ℂ) : HasStrictDerivAt V d t := by
    simpa only [V,id_eq,add_comm,mul_one] using ((hasStrictDerivAt_id t).const_mul d).add_const c
  have hu : ∀ᶠ t in 𝓝 (0 : ℂ), U t ∈ Complex.slitPlane :=
    (du 0).hasDerivAt.continuousAt (Complex.isOpen_slitPlane.mem_nhds (by simpa [U] using ha))
  have hv : ∀ᶠ t in 𝓝 (0 : ℂ), V t ∈ Complex.slitPlane :=
    (dv 0).hasDerivAt.continuousAt (Complex.isOpen_slitPlane.mem_nhds (by simpa [V] using hc))
  have hY : Y 0 ≠ 0 := mul_ne_zero (OSR.SymbolicDerivative.FnC.sqrt_ne_zero hu.self_of_nhds)
    (OSR.SymbolicDerivative.FnC.sqrt_ne_zero hv.self_of_nhds)
  have hYd : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ Y t := by
    filter_upwards [hu,hv] with t ht hs
    exact (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (du t) ht).hasDerivAt.differentiableAt.mul
      (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (dv t) hs).hasDerivAt.differentiableAt
  have hYs : ∀ᶠ t in 𝓝 (0 : ℂ), Y t^2 = U t*V t := .of_forall fun t => by
    simp only [Y,mul_pow,OSR.SymbolicDerivative.FnC.sqrt_sq]
  refine odd_two_radical_endpoint a b c d j p q hj (Complex.slitPlane_ne_zero ha)
    (Complex.slitPlane_ne_zero hc) (Y := Y)
    (G := fun t => (U t)^((1/2 : ℂ)+(p : ℂ))*(V t)^((1/2 : ℂ)+(q : ℂ))) ?_ ?_
  · filter_upwards [hu,hv] with t ht hs
    change (U t)^((1/2 : ℂ)+(p : ℂ))*(V t)^((1/2 : ℂ)+(q : ℂ)) = _
    rw [complex_binomial_half_order (Complex.slitPlane_ne_zero ht),
      complex_binomial_half_order (Complex.slitPlane_ne_zero hs),div_mul_div_comm]
  · intro N D hD
    have hd : (a*d+b*c)^2-4*(a*c)*(b*d) ≠ 0 := by
      rw [show (a*d+b*c)^2-4*(a*c)*(b*d) = (a*d-b*c)^2 by ring]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hgap)
    have hQ : ∀ᶠ t in 𝓝 (0 : ℂ), Y t^2 = a*c+(a*d+b*c)*t+b*d*t^2 :=
      hYs.mono fun t ht => by rw [ht]; dsimp [U,V]; ring
    obtain ⟨s,z,H,_,_,hH⟩ := complex_conic_rational_integral_near hd hY hYd hQ N D hD
    exact ⟨_,hH⟩

end OSR.RubiExtension.Toolkit
