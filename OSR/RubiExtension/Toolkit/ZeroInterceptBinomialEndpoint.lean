module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.Polynomial
import OSR.RubiExtension.Toolkit.HalfMonomial
import OSR.RubiExtension.Toolkit.RealBinomialCubic
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.RubiExtension.Toolkit.RealConicEndpoint
import OSR.RubiExtension.Toolkit.RealPrimitiveGluing

@[expose] public section

/-! # The real endpoint after collecting a zero-intercept half-order -/

namespace OSR.RubiExtension.Toolkit

open Filter Set Polynomial
open scoped Topology

private theorem binomial_rational_germ_zero (a b : ℝ) (l : ℕ) :
    RationalGerm 0 (fun t => a+b*t^l) :=
  (RationalGerm.constant a).add ((RationalGerm.pow l).const_mul b)

private theorem real_low_two_radical_integral_near_zero (a b c d : ℝ) (l : ℕ)
    (ha : 0 < a) (hc : 0 < c) (hl₀ : l ≠ 0) (hl : l = 1 ∨ (l = 2 ∧ b*d = 0) ∨ a*d = b*c)
    {R : ℝ → ℝ} (hR : RationalGerm 0 R) :
    ∃ F : ℝ → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt F (R t/(Real.sqrt (a+b*t^l)*Real.sqrt (c+d*t^l))) t := by
  let U (t : ℝ) := a+b*t^l
  let V (t : ℝ) := c+d*t^l
  let Y (t : ℝ) := Real.sqrt (U t)*Real.sqrt (V t)
  have hU : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < U t :=
    continuousAt_const.eventually_lt (by dsimp [U]; fun_prop) (by simpa [U, zero_pow hl₀] using ha)
  have hV : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < V t :=
    continuousAt_const.eventually_lt (by dsimp [V]; fun_prop) (by simpa [V, zero_pow hl₀] using hc)
  have hY : 0 < Y 0 := mul_pos (Real.sqrt_pos.mpr hU.self_of_nhds) (Real.sqrt_pos.mpr hV.self_of_nhds)
  have hYs : (fun t => (Y t)^2) =ᶠ[𝓝 (0 : ℝ)] fun t => U t*V t := by
    filter_upwards [hU,hV] with t hu hv
    dsimp only [Y]
    rw [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  by_cases hd : a*d = b*c
  · let k := Real.sqrt (c/a)
    have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hc ha)
    have hk₂ : k^2 = c/a := Real.sq_sqrt (div_nonneg hc.le ha.le)
    have hVU (t : ℝ) : V t = (c/a)*U t := by
      dsimp [U,V]
      field_simp [ha.ne']
      linear_combination t^l*hd
    have hlin : Y =ᶠ[𝓝 (0 : ℝ)] fun t => k*U t := by
      filter_upwards [hYs,hU,hV] with t ht hu hv
      have h₂ : Y t ^ 2 = (k*U t)^2 := by rw [ht, hVU, mul_pow, hk₂]; ring
      have he := (sq_eq_sq_iff_abs_eq_abs _ _).mp h₂
      rwa [abs_of_pos (show 0 < Y t from mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)),
        abs_of_pos (mul_pos hk hu)] at he
    have hlinR : RationalGerm 0 (fun t => k*U t) := (binomial_rational_germ_zero a b l).const_mul k
    obtain ⟨F,hF⟩ := (hR.div hlinR (mul_ne_zero hk.ne' hU.self_of_nhds.ne')).real_integral_near
    exact ⟨F,(hF.and hlin).mono fun t ⟨h,hy⟩ => h.congr_deriv (by change _ = R t/Y t; rw [hy])⟩
  · have hconic : ∃ p₁ p₂ : ℝ, p₁^2-4*(a*c)*p₂ ≠ 0 ∧
        ∀ t, U t*V t = a*c+p₁*t+p₂*t^2 := by
      rcases hl with hl | ⟨hl,hbd⟩ | he
      · refine ⟨a*d+b*c,b*d,?_,fun t => ?_⟩
        · rw [show (a*d+b*c)^2-4*(a*c)*(b*d) = (a*d-b*c)^2 by ring]
          exact pow_ne_zero 2 (sub_ne_zero.mpr hd)
        · simp only [U,V,hl,pow_one]
          ring
      · refine ⟨0,a*d+b*c,?_,fun t => ?_⟩
        · have hs : (a*d+b*c)^2 = (a*d-b*c)^2 + 4*(a*c)*(b*d) := by ring
          rw [hbd,mul_zero,add_zero] at hs
          have hh : a*d+b*c ≠ 0 := fun he => pow_ne_zero 2 (sub_ne_zero.mpr hd) (by rw [← hs,he,zero_pow two_ne_zero])
          simpa only [zero_pow two_ne_zero, zero_sub, neg_ne_zero] using
            (mul_ne_zero (by positivity : 4*(a*c) ≠ 0) hh)
        · have h := congrArg (fun z : ℝ => z*t^4) hbd
          simp only [U,V,hl,zero_mul,add_zero]
          linear_combination h
      · exact (hd he).elim
    obtain ⟨p₁,p₂,hdisc,hprod⟩ := hconic
    have hsq : (fun t => (Y t)^2) =ᶠ[𝓝 (0 : ℝ)] fun t => a*c+p₁*t+p₂*t^2 :=
      hYs.mono fun t ht => ht.trans (hprod t)
    have hYd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Y t := by
      filter_upwards [hU,hV] with t hu hv
      have hu' : DifferentiableAt ℝ U t := by dsimp [U]; fun_prop
      have hv' : DifferentiableAt ℝ V t := by dsimp [V]; fun_prop
      exact ((Real.hasDerivAt_sqrt hu.ne').differentiableAt.comp t hu').mul
        ((Real.hasDerivAt_sqrt hv.ne').differentiableAt.comp t hv')
    obtain ⟨N,D,hD,he⟩ := hR
    obtain ⟨s,w,F,_,_,hF⟩ := real_conic_rational_integral_near hdisc hY.ne' hYd hsq N D hD
    exact ⟨fun t => F ((Y t-w)/(t-s)), (hF.and he).mono fun t ⟨h,ht⟩ =>
      h.congr_deriv (by change _ = R t/Y t; rw [ht])⟩

/-- Even source weight with one zero-intercept half-order. If the net
weight after collection is positive, assigning the source value zero at
zero gives a regular extension. The other intercepts are positive; their
slopes may vanish or their roots may coincide. -/
theorem real_zero_intercept_even_binomial_at_zero (a b c d f : ℝ) (j p q r : ℤ)
    (ha : 0 < a) (hc : 0 < c) (hf : 0 < f) (hj : 0 ≤ j+r) :
    ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F
      (if x = 0 then 0 else x^(2*j)*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ)) *
        (c+d*x^2)^((1/2 : ℝ)+(q : ℝ))*(f*x^2)^((1/2 : ℝ)+(r : ℝ))) x := by
  let U (t : ℝ) := a+b*t
  let V (t : ℝ) := c+d*t
  let R (t : ℝ) := t^(j+r)*(U t)^(p+1)*(V t)^(q+1)
  let Y (t : ℝ) := Real.sqrt (U t)*Real.sqrt (V t)
  let k := f^(r+1 : ℤ)/Real.sqrt f
  let S (x : ℝ) := k * |x| * (R (x^2)/Y (x^2))
  have hU₀ : 0 < U 0 := by simpa [U] using ha
  have hV₀ : 0 < V 0 := by simpa [V] using hc
  have hUc : ContinuousAt U 0 := by dsimp [U]; fun_prop
  have hVc : ContinuousAt V 0 := by dsimp [V]; fun_prop
  have hY₀ : Y 0 ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hU₀).ne' (Real.sqrt_pos.mpr hV₀).ne'
  have hYc : ContinuousAt Y 0 := hUc.sqrt.mul hVc.sqrt
  have hRc : ContinuousAt R 0 :=
    ((continuousAt_id.zpow₀ (j+r) (Or.inr hj)).mul (hUc.zpow₀ (p+1) (Or.inl hU₀.ne'))).mul
      (hVc.zpow₀ (q+1) (Or.inl hV₀.ne'))
  have hsquare : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t^2) 0 := continuousAt_id.pow 2
    simpa only [zero_pow two_ne_zero] using h.tendsto
  have hRatio : ContinuousAt (fun x : ℝ => R (x^2)/Y (x^2)) 0 := by
    simpa only [ContinuousAt, Function.comp_def, Pi.div_apply, zero_pow two_ne_zero] using
      ((hRc.div hYc hY₀).tendsto.comp hsquare)
  have hSc : ContinuousAt S 0 := (continuousAt_const.mul continuousAt_id.abs).mul hRatio
  have hRg : RationalGerm 0 R := by
    have hId : RationalGerm (0 : ℝ) (fun t => t) := by simpa using RationalGerm.pow 1
    have hUg : RationalGerm 0 U := by simpa only [U,pow_one] using binomial_rational_germ_zero a b 1
    have hVg : RationalGerm 0 V := by simpa only [V,pow_one] using binomial_rational_germ_zero c d 1
    exact ((hId.zpow _ (fun h => (not_lt_of_ge hj h).elim)).mul
      (hUg.zpow _ (fun _ => hU₀.ne'))).mul (hVg.zpow _ (fun _ => hV₀.ne'))
  obtain ⟨F,hF⟩ := real_low_two_radical_integral_near_zero a b c d 1 ha hc one_ne_zero (Or.inl rfl) hRg
  simp only [pow_one] at hF
  have hsign : ∀ᶠ x in 𝓝[≠] (0 : ℝ), S x = (if x < 0 then -k else k)*x*(R (x^2)/Y (x^2)) := by
    apply Eventually.of_forall
    intro x
    by_cases h : x < 0
    · simp only [S, ite_eq_left h, abs_of_neg h, mul_neg, neg_mul]
    · simp only [S, ite_eq_right h, abs_of_nonneg (le_of_not_gt h)]
  obtain ⟨L,M,hjoined⟩ := real_signed_square_endpoint hF hsign hSc
  have hue := hsquare.eventually (continuousAt_const.eventually_lt hUc hU₀)
  have hve := hsquare.eventually (continuousAt_const.eventually_lt hVc hV₀)
  refine ⟨fun t => if t < 0 then -(k/2 * F (t^2)) - L else if 0 < t then k/2 * F (t^2) - M else 0, ?_⟩
  filter_upwards [hjoined,hue,hve] with x hx hu hv
  apply hx.congr_deriv
  by_cases h : x = 0
  · simp [h,S]
  · rw [ite_eq_right h, real_half_order hu p, real_half_order hv q]
    have he := real_half_monomial_sign hf h r
    simp only [← one_div] at he
    rw [he]
    change k * |x| * ((x^2)^(j+r)*(U (x^2))^(p+1)*(V (x^2))^(q+1)/Y (x^2)) = _
    have hpow : (x^2)^(j+r) = x^(2*j)*x^(2*r) := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_cast
      rw [show (2 : ℤ)*(j+r) = 2*j+2*r by ring, zpow_add₀ h]
    rw [hpow, zpow_add_one₀ h]
    have ha' : k * |x| = (if x < 0 then -k else k)*x := by
      by_cases hneg : x < 0
      · simp [hneg, abs_of_neg]
      · simp [hneg, abs_of_nonneg (le_of_not_gt hneg)]
    rw [ha']
    simp only [U,V,Y,k,div_eq_mul_inv,mul_inv]
    ring

private theorem real_two_radicals_even_near_zero (a b c d : ℝ) (n p q : ℤ)
    (hb : b ≠ 0) (hd : d ≠ 0) (ha : 0 < a) (hc : 0 < c) (hn : 0 ≤ n)
    (hρ : Function.Injective ![(0 : ℝ),-a/b,-c/d]) :
    ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F
      (x^(2*n)*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ))*(c+d*x^2)^((1/2 : ℝ)+(q : ℝ))) x := by
  obtain ⟨l,m,s,_,_,_,w,D,A,B,C,L,R,_,h⟩ :=
    real_two_radical_even_at_zero a b c d 0 1 n p q 0 hb hd one_ne_zero ha hc hn (by omega) hρ
  exact ⟨_, h.mono fun _ hx => by simpa only [zpow_zero,mul_one] using hx⟩

private theorem real_even_two_radical_primitive_near_zero (a b c d : ℝ) (n p q : ℤ)
    (ha : 0 < a) (hc : 0 < c) (hn : 0 ≤ n) :
    ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F
      (x^(2*n)*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ))*(c+d*x^2)^((1/2 : ℝ)+(q : ℝ))) x := by
  by_cases hlow : b*d = 0 ∨ a*d = b*c
  · let U (x : ℝ) := a+b*x^2
    let V (x : ℝ) := c+d*x^2
    let R (x : ℝ) := x^(2*n)*(U x)^(p+1)*(V x)^(q+1)
    have hU₀ : 0 < U 0 := by simpa [U] using ha
    have hV₀ : 0 < V 0 := by simpa [V] using hc
    have hU : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < U t := continuousAt_const.eventually_lt
      (by dsimp [U]; fun_prop) hU₀
    have hV : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < V t := continuousAt_const.eventually_lt
      (by dsimp [V]; fun_prop) hV₀
    have hR : RationalGerm 0 R := by
      have hId : RationalGerm (0 : ℝ) (fun t => t) := by simpa using RationalGerm.pow 1
      exact ((hId.zpow _ (fun h => (by omega : False).elim)).mul
        ((binomial_rational_germ_zero a b 2).zpow _ (fun _ => hU₀.ne'))).mul
        ((binomial_rational_germ_zero c d 2).zpow _ (fun _ => hV₀.ne'))
    obtain ⟨F,hF⟩ := real_low_two_radical_integral_near_zero a b c d 2 ha hc two_ne_zero
      (Or.inr (hlow.imp_left fun he => ⟨rfl,he⟩)) hR
    refine ⟨F,?_⟩
    filter_upwards [hF,hU,hV] with t ht hu hv
    refine ht.congr_deriv ?_
    rw [real_half_order hu p,real_half_order hv q]
    simp only [R,U,V,div_eq_mul_inv,mul_inv]
    ring
  · have hbd : b*d ≠ 0 := fun he => hlow (Or.inl he)
    have hb := left_ne_zero_of_mul hbd
    have hd := right_ne_zero_of_mul hbd
    have hA : -a/b ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha.ne') hb
    have hB : -c/d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc.ne') hd
    have hAB : -a/b ≠ -c/d := by
      intro h
      apply hlow
      right
      have he := (div_eq_div_iff hb hd).mp h
      linarith
    have hρ : Function.Injective ![(0 : ℝ),-a/b,-c/d] := by
      intro i k he
      fin_cases i <;> fin_cases k <;>
        first | rfl | exact (hA he).elim | exact (hA he.symm).elim |
          exact (hB he).elim | exact (hB he.symm).elim | exact (hAB he).elim | exact (hAB he.symm).elim
    exact real_two_radicals_even_near_zero a b c d n p q hb hd ha hc hn hρ

/-- Odd source weight with a zero-intercept radical gives an even weight
on each half-line. With strictly positive collected weight the two
primitives join at zero, including when the remaining roots collide or
a slope vanishes. -/
theorem real_zero_intercept_odd_binomial_at_zero (a b c d f : ℝ) (j p q r : ℤ)
    (ha : 0 < a) (hc : 0 < c) (hf : 0 < f) (hj : 0 < j+r+1) :
    ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F
      (if x = 0 then 0 else x^(2*j+1)*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ)) *
        (c+d*x^2)^((1/2 : ℝ)+(q : ℝ))*(f*x^2)^((1/2 : ℝ)+(r : ℝ))) x := by
  let n := j+r+1
  let k := f^(r+1 : ℤ)/Real.sqrt f
  let U (x : ℝ) := (a+b*x^2)^((1/2 : ℝ)+(p : ℝ))
  let V (x : ℝ) := (c+d*x^2)^((1/2 : ℝ)+(q : ℝ))
  let M (x : ℝ) := k*x^(2*n)*U x*V x
  let S (x : ℝ) := k * |x| * x^(2*n-1)*U x*V x
  have hUc : ContinuousAt U 0 := by
    have h : ContinuousAt (fun x : ℝ => a+b*x^2) 0 := by fun_prop
    exact h.rpow_const (Or.inl (by simpa using ha.ne'))
  have hVc : ContinuousAt V 0 := by
    have h : ContinuousAt (fun x : ℝ => c+d*x^2) 0 := by fun_prop
    exact h.rpow_const (Or.inl (by simpa using hc.ne'))
  have hn : 0 ≤ 2*n-1 := by dsimp [n]; omega
  have hSc : ContinuousAt S 0 := (((continuousAt_const.mul continuousAt_id.abs).mul
    (continuousAt_id.zpow₀ _ (Or.inr hn))).mul hUc).mul hVc
  have hS (x : ℝ) (hx : x ≠ 0) : S x = if x < 0 then -M x else M x := by
    have hpow : x*x^(2*n-1) = x^(2*n) := by
      rw [mul_comm, ← zpow_add_one₀ hx, sub_add_cancel]
    by_cases h : x < 0
    · rw [ite_eq_left h, show S x = -(k*(x*x^(2*n-1))*U x*V x) by dsimp [S]; rw [abs_of_neg h]; ring,
        hpow]
    · rw [ite_eq_right h, show S x = k*(x*x^(2*n-1))*U x*V x by
        dsimp [S]; rw [abs_of_nonneg (le_of_not_gt h)]; ring, hpow]
  obtain ⟨F,hF⟩ := real_even_two_radical_primitive_near_zero a b c d n p q ha hc (by dsimp [n]; omega)
  have hdF : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun t => k*F t) (M x) x := by
    filter_upwards [hF] with x hx
    exact (HasDerivAt.const_mul k hx).congr_deriv (by dsimp [M,U,V]; ring)
  have hside : ∀ᶠ x in 𝓝[≠] (0 : ℝ), S x = if x < 0 then -M x else M x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hS x (by simpa using hx)
  obtain ⟨L,R,hJ⟩ := RealPrimitiveGluing.exists_hasDerivAt_signed_join hdF hside hSc
  refine ⟨_, hJ.mono fun x hx => hx.congr_deriv ?_⟩
  by_cases hz : x = 0
  · simp [hz,S]
  · rw [ite_eq_right hz, hS x hz]
    have he := real_half_monomial_sign hf hz r
    simp only [← one_div] at he
    rw [he]
    change (if x < 0 then -(k*x^(2*n)*U x*V x) else k*x^(2*n)*U x*V x) =
      x^(2*j+1)*U x*V x*((if x < 0 then -k else k)*x^(2*r+1))
    rw [show 2*n = (2*j+1)+(2*r+1) by dsimp [n]; ring, zpow_add₀ hz]
    split <;> ring

/-- With positive remaining intercepts, one zero-intercept half-order has
an original-variable primitive through the real origin whenever its net
monomial order is positive. Constant and proportional remaining factors
are included. -/
theorem real_zero_intercept_binomial_at_zero (a b c d f : ℝ) (m p q r : ℤ)
    (ha : 0 < a) (hc : 0 < c) (hf : 0 < f) (hm : 0 < m+2*r+1) :
    ∃ F : ℝ → ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F
      (if x = 0 then 0 else x^m*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ)) *
        (c+d*x^2)^((1/2 : ℝ)+(q : ℝ))*(f*x^2)^((1/2 : ℝ)+(r : ℝ))) x := by
  obtain ⟨j,h | h⟩ := Int.even_or_odd' m
  · subst m
    exact real_zero_intercept_even_binomial_at_zero a b c d f j p q r ha hc hf (by omega)
  · subst m
    exact real_zero_intercept_odd_binomial_at_zero a b c d f j p q r ha hc hf (by omega)

end OSR.RubiExtension.Toolkit
