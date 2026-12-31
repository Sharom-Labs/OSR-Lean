module

public import OSR.RubiExtension.Toolkit.RealBinomialCubic
public import OSR.RubiExtension.Toolkit.TwoRadicalOddEndpoint

@[expose] public section

/-! # Cancellation of an integral zero-intercept factor at the origin -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology

/-- Collect the monomial and integral zero-intercept orders before
checking regularity. The equality does not assign a value to the
uncancelled expression at a removable singularity. -/
theorem integral_zero_intercept_collect {K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    (f : K) (m r : ℤ) : x^m*(f*x^2)^r = f^r*x^(m+2*r) := by
  rw [mul_zpow, ← zpow_natCast, ← zpow_mul, zpow_add₀ hx]
  norm_num
  ring

/-- An integer-order factor `f*x²` adds its order to the even weight.
At a removable singularity the derivative is the collected source,
including its possibly nonzero value at the origin. -/
theorem real_integral_zero_intercept_even_at_zero (a b c d f : ℝ) (j p q r : ℤ)
    (hb : b ≠ 0) (hd : d ≠ 0) (ha : 0 < a) (hc : 0 < c) (hj : 0 ≤ j+r)
    (hinj : Function.Injective ![0, -a/b, -c/d]) :
    let U (x : ℝ) := (a+b*x^2)^((1/2 : ℝ)+(p : ℝ))
    let V (x : ℝ) := (c+d*x^2)^((1/2 : ℝ)+(q : ℝ))
    let S (x : ℝ) := f^r*x^(2*(j+r))*U x*V x
    (∀ x : ℝ, x ≠ 0 → x^(2*j)*U x*V x*(f*x^2)^r = S x) ∧
      ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F (S x) x := by
  intro U V S
  refine ⟨?_, ?_⟩
  · intro x hx
    calc
      _ = (x^(2*j)*(f*x^2)^r)*U x*V x := by ring
      _ = S x := by rw [integral_zero_intercept_collect hx, ← mul_add]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF⟩ :=
    real_two_radical_even_at_zero a b c d 1 1 (j+r) p q 0 hb hd one_ne_zero ha hc hj
      (fun h => (lt_irrefl _ h).elim) hinj
  have hF' : ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt F (x^(2*(j+r))*U x*V x*(1+1*x^2)^(0 : ℤ)) x := ⟨_,hF⟩
  obtain ⟨F,hF'⟩ := hF'
  refine ⟨fun t => f^r*F t,?_⟩
  filter_upwards [hF'] with x hx
  simpa only [zpow_zero,mul_one,mul_assoc,S] using hx.const_mul (f^r)

/-- Complex counterpart. Only the two half-order intercepts require a
slit test. The coefficient `f^r` is an integral power, so collecting
it introduces no principal-root phase. -/
theorem complex_integral_zero_intercept_even_at_zero (a b c d f : ℂ) (j p q r : ℤ)
    (ha : a ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) (hb : b ≠ 0) (hd : d ≠ 0)
    (hgap : a*d ≠ b*c) (hj : 0 ≤ j+r) :
    let U (x : ℂ) := (a+b*x^2)^((1/2 : ℂ)+(p : ℂ))
    let V (x : ℂ) := (c+d*x^2)^((1/2 : ℂ)+(q : ℂ))
    let S (x : ℂ) := f^r*x^(2*(j+r))*U x*V x
    (∀ x : ℂ, x ≠ 0 → x^(2*j)*U x*V x*(f*x^2)^r = S x) ∧
      ∃ F : ℂ → ℂ, ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt F (S x) x := by
  intro U V S
  refine ⟨?_, ?_⟩
  · intro x hx
    calc
      _ = (x^(2*j)*(f*x^2)^r)*U x*V x := by ring
      _ = S x := by rw [integral_zero_intercept_collect hx, ← mul_add]
  obtain ⟨_,_,_,_,_,hF⟩ :=
    complex_two_radical_even_near_zero a b c d 1 0 (j+r).toNat p q 0 ha hc hb hd hgap
      (fun h => (lt_irrefl _ h).elim)
  have hF' : ∃ F : ℂ → ℂ, ∀ᶠ x in 𝓝 (0 : ℂ),
      HasDerivAt F (x^(2*(j+r).toNat)*U x*V x*(1+0*x^2)^(0 : ℤ)) x := ⟨_,hF⟩
  obtain ⟨F,hF'⟩ := hF'
  refine ⟨fun t => f^r*F t,?_⟩
  filter_upwards [hF'] with x hx
  have he : x^(2*(j+r).toNat) = x^(2*(j+r)) := by
    rw [← zpow_natCast, Nat.cast_mul, Int.toNat_of_nonneg hj]
    rfl
  simpa only [he,zpow_zero,mul_one,mul_assoc,S,U,V] using hx.const_mul (f^r)

private theorem scale_collected_odd {K : Type} [RCLike K] (f : K) (j r : ℤ) (U V : K → K)
    (h : ∃ F : K → K, ∀ᶠ x in 𝓝 (0 : K), HasDerivAt F (x^(2*(j+r)+1)*(U x*V x)) x) :
    let S (x : K) := f^r*x^(2*(j+r)+1)*(U x*V x)
    (∀ x : K, x ≠ 0 → x^(2*j+1)*U x*V x*(f*x^2)^r = S x) ∧
      ∃ F : K → K, ∀ᶠ x in 𝓝 (0 : K), HasDerivAt F (S x) x := by
  intro S
  obtain ⟨F,hF⟩ := h
  refine ⟨?_, fun t => f^r*F t,?_⟩
  · intro x hx
    calc
      _ = (x^(2*j+1)*(f*x^2)^r)*(U x*V x) := by ring
      _ = S x := by
        rw [integral_zero_intercept_collect hx, show 2*j+1+2*r = 2*(j+r)+1 by ring]
  · filter_upwards [hF] with x hx
    simpa only [S,mul_assoc] using hx.const_mul (f^r)

/-- Odd monomial weight and an integral zero-intercept factor: after
collecting powers the regular origin is on the conic pullback. -/
theorem real_integral_zero_intercept_odd_at_zero (a b c d f : ℝ) (j p q r : ℤ)
    (ha : 0 < a) (hc : 0 < c) (hgap : a*d ≠ b*c) (hj : 0 ≤ j+r) :
    let U (x : ℝ) := (a+b*x^2)^((1/2 : ℝ)+(p : ℝ))
    let V (x : ℝ) := (c+d*x^2)^((1/2 : ℝ)+(q : ℝ))
    let S (x : ℝ) := f^r*x^(2*(j+r)+1)*(U x*V x)
    (∀ x : ℝ, x ≠ 0 → x^(2*j+1)*U x*V x*(f*x^2)^r = S x) ∧
      ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F (S x) x := by
  intro U V
  exact scale_collected_odd f j r U V (real_two_radical_odd_near_zero a b c d (j+r) p q hj ha hc hgap)

/-- Complex odd conic pullback of the collected source, on the local
sheet determined by the two nonzero intercepts. -/
theorem complex_integral_zero_intercept_odd_at_zero (a b c d f : ℂ) (j p q r : ℤ)
    (ha : a ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) (hgap : a*d ≠ b*c) (hj : 0 ≤ j+r) :
    let U (x : ℂ) := (a+b*x^2)^((1/2 : ℂ)+(p : ℂ))
    let V (x : ℂ) := (c+d*x^2)^((1/2 : ℂ)+(q : ℂ))
    let S (x : ℂ) := f^r*x^(2*(j+r)+1)*(U x*V x)
    (∀ x : ℂ, x ≠ 0 → x^(2*j+1)*U x*V x*(f*x^2)^r = S x) ∧
      ∃ F : ℂ → ℂ, ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt F (S x) x := by
  intro U V
  exact scale_collected_odd f j r U V (complex_two_radical_odd_near_zero a b c d (j+r) p q hj ha hc hgap)

end OSR.RubiExtension.Toolkit
