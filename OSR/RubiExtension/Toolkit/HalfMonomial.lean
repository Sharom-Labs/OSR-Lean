module

public import OSR.RubiExtension.Toolkit.RealBinomialNormalization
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
