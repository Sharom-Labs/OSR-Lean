module

public import OSR.RubiExtension.Toolkit.RealBinomialNormalization
public import OSR.RubiExtension.Toolkit.RealPrimitiveGluing
public import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.Hypergeometric3F2Calc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A half-order factor with zero intercept

A half-order of `b*x²` can be collected into the monomial away from zero.
The coefficient is chosen on the original sheet, so in particular it
need not be a principal power of `b`. -/
namespace OSR.RubiExtension.Toolkit

open Filter
open scoped Topology

private theorem half_monomial_sheet {K : Type} [RCLike K] {Y : K → K} {b x : K}
    (hb : b ≠ 0) (hx : x ≠ 0) (hc : ContinuousAt Y x)
    (hs : ∀ᶠ t in 𝓝 x, Y t ^ 2 = b*t^2) :
    Y x / x ≠ 0 ∧ (Y x / x)^2 = b ∧ ∀ᶠ t in 𝓝 x, Y t = (Y x / x)*t := by
  have hd : ∀ᶠ t in 𝓝 x, (Y t/t)^2 = b := by
    filter_upwards [hs,continuousAt_id.eventually_ne hx] with t ht hn
    rw [div_pow, ht]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (show t ≠ 0 from hn))
  have he := hd.self_of_nhds
  refine ⟨fun h => hb (by rw [← he,h,zero_pow two_ne_zero]), he, ?_⟩
  filter_upwards [OSR.Toolkit.eventually_eq_of_sq (hc.div continuousAt_id hx) hd hb,
    continuousAt_id.eventually_ne hx] with t ht hn
  exact (div_eq_iff hn).mp ht

private theorem half_monomial_value {K : Type} [RCLike K] {b t s : K} {j : ℤ}
    (ht : t ≠ 0) (hs : s ≠ 0) :
    (b*t^2)^(j+1 : ℤ)/(s*t) = (b^(j+1 : ℤ)/s)*t^(2*j+1 : ℤ) := by
  rw [mul_zpow, ← zpow_natCast, ← zpow_mul]
  change b^(j+1 : ℤ) * t^((2 : ℤ)*(j+1)) / (s*t) = _
  rw [show (2 : ℤ)*(j+1) = (2*j+1)+1 by ring,
    zpow_add_one₀ ht]
  field_simp

/-- Over the reals the slope in the sheet `s*x` incorporates the sign of
`x`; this equality is local on each side of the origin. -/
theorem real_collect_half_monomial {b x : ℝ} (h : 0 < b*x^2) (j : ℤ) :
    let s := Real.sqrt (b*x^2)/x
    s ≠ 0 ∧ s^2 = b ∧ ∀ᶠ t in 𝓝 x,
      (b*t^2)^((2 : ℝ)⁻¹+(j : ℝ)) = (b^(j+1 : ℤ)/s)*t^(2*j+1 : ℤ) := by
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hc : ContinuousAt (fun t : ℝ => b*t^2) x := by fun_prop
  have hp := continuousAt_const.eventually_lt hc h
  obtain ⟨hs, hsq, he⟩ := half_monomial_sheet hb hx hc.sqrt
    (hp.mono fun _ ht => Real.sq_sqrt ht.le)
  refine ⟨hs,hsq,?_⟩
  filter_upwards [he,hp,continuousAt_id.eventually_ne hx] with t ht hpos hn
  rw [show (b*t^2)^((2 : ℝ)⁻¹+(j : ℝ)) = (b*t^2)^(j+1 : ℤ)/Real.sqrt (b*t^2) by
    simpa only [one_div] using real_half_order hpos j, ht]
  exact half_monomial_value hn hs

/-- On each real half-line the monomial coefficient has a fixed sign. -/
theorem real_half_monomial_sign {b t : ℝ} (hb : 0 < b) (ht : t ≠ 0) (j : ℤ) :
    (b*t^2)^((2 : ℝ)⁻¹+(j : ℝ)) =
      (if t < 0 then -(b^(j+1 : ℤ)/Real.sqrt b) else b^(j+1 : ℤ)/Real.sqrt b)*t^(2*j+1 : ℤ) := by
  have hp : 0 < b*t^2 := mul_pos hb (sq_pos_of_ne_zero ht)
  rw [show (b*t^2)^((2 : ℝ)⁻¹+(j : ℝ)) = (b*t^2)^(j+1 : ℤ)/Real.sqrt (b*t^2) by
    simpa only [one_div] using real_half_order hp j, Real.sqrt_mul hb.le, Real.sqrt_sq_eq_abs]
  have hroot := (Real.sqrt_pos.mpr hb).ne'
  rcases lt_or_gt_of_ne ht with h | h
  · rw [ite_eq_left h, abs_of_neg h, mul_neg]
    rw [div_neg, half_monomial_value (j := j) ht hroot, neg_mul]
  · rw [ite_eq_right h.not_gt, abs_of_pos h]
    exact half_monomial_value ht hroot

/-- Two original-variable primitives for the collected powers can be
matched at zero when the original product is continuous there. Their
limits are furnished by the derivative bound, not assumed of the charts. -/
theorem real_half_monomial_join {b : ℝ} (hb : 0 < b) (j : ℤ)
    {left right coefficient source : ℝ → ℝ}
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), source t = (b*t^2)^((2 : ℝ)⁻¹+(j : ℝ))*coefficient t)
    (hc : ContinuousAt source 0)
    (hl : ∀ᶠ t in 𝓝[<] (0 : ℝ), HasDerivAt left
      (-(b^(j+1 : ℤ)/Real.sqrt b)*t^(2*j+1 : ℤ)*coefficient t) t)
    (hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt right
      ((b^(j+1 : ℤ)/Real.sqrt b)*t^(2*j+1 : ℤ)*coefficient t) t) :
    ∃ L R : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun x => if x < 0 then left x - L else if 0 < x then right x - R else 0)
        (source t) t := by
  have dl : ∀ᶠ t in 𝓝[<] (0 : ℝ), HasDerivAt left (source t) t := by
    filter_upwards [hl, he.filter_mono (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin] with t hd h ht
    rw [h, real_half_monomial_sign hb (ne_of_lt ht), ite_eq_left (show t < 0 from ht)]
    exact hd
  have dr : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt right (source t) t := by
    filter_upwards [hr, he.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin] with t hd h ht
    rw [h, real_half_monomial_sign hb (ne_of_gt ht), ite_eq_right (not_lt_of_ge (le_of_lt ht))]
    exact hd
  obtain ⟨L,R,_,_,h⟩ := OSR.RubiExtension.RealPrimitiveGluing.exists_hasDerivAt_join dl dr hc
  refine ⟨L,R,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp dl, eventually_nhdsWithin_iff.mp dr] with t hL hR
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply ((hL ht).sub_const L).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact ite_eq_left hx
  · exact h
  · apply ((hR ht).sub_const R).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (ite_eq_right (not_lt_of_ge (le_of_lt hx))).trans (ite_eq_left hx)

/-- Over the complexes the phase is fixed by the principal root of the
original base, not by a principal root of the slope. -/
theorem complex_collect_half_monomial {b x : ℂ} (h : b*x^2 ∈ Complex.slitPlane) (j : ℤ) :
    let s := OSR.ComplexFunctions.sqrt (b*x^2)/x
    s ≠ 0 ∧ s^2 = b ∧ ∀ᶠ t in 𝓝 x,
      (b*t^2)^((2 : ℂ)⁻¹+(j : ℂ)) = (b^(j+1 : ℤ)/s)*t^(2*j+1 : ℤ) := by
  have h₀ := Complex.slitPlane_ne_zero h
  have hb : b ≠ 0 := by rintro rfl; simp at h₀
  have hx : x ≠ 0 := by rintro rfl; simp at h₀
  have hd : HasStrictDerivAt (fun t : ℂ => b*t^2) (b*(2*x)) x := by
    simpa [id_eq] using ((hasStrictDerivAt_id x).fun_pow 2).const_mul b
  open OSR.SymbolicDerivative.FnC in
  have hc := (hasStrictDerivAt_sqrt_comp hd h).hasDerivAt.continuousAt
  obtain ⟨hs, hsq, he⟩ := half_monomial_sheet hb hx hc
    (.of_forall fun t => OSR.SymbolicDerivative.FnC.sqrt_sq (b*t^2))
  refine ⟨hs,hsq,?_⟩
  filter_upwards [he,hd.hasDerivAt.continuousAt (Complex.isOpen_slitPlane.mem_nhds h),
    continuousAt_id.eventually_ne hx] with t ht hcut hn
  let u := b*t^2
  have hu := Complex.slitPlane_ne_zero hcut
  have hv := OSR.SymbolicDerivative.FnC.sqrt_ne_zero hcut
  have heq : u^((2 : ℂ)⁻¹+(j : ℂ)) = u^(j+1 : ℤ)/OSR.ComplexFunctions.sqrt u := by
    rw [Complex.cpow_add _ _ hu, Complex.cpow_intCast, zpow_add_one₀ hu, ← OSR.ComplexFunctions.sqrt]
    apply (eq_div_iff hv).2
    calc
      _ = u^j*(OSR.ComplexFunctions.sqrt u)^2 := by ring
      _ = _ := by rw [OSR.SymbolicDerivative.FnC.sqrt_sq]
  change u^((2 : ℂ)⁻¹+(j : ℂ)) = _
  rw [heq,show OSR.ComplexFunctions.sqrt u = _ from ht]
  exact half_monomial_value hn hs

end OSR.RubiExtension.Toolkit
