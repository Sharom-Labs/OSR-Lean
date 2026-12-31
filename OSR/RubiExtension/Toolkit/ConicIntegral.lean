module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import OSR.RubiExtension.Toolkit.RationalIntegral
import OSR.RubiExtension.Toolkit.SquareNormalization

@[expose] public section

/-! # Real and complex B4 for nonsingular conics

An anchor can be taken in the neighboring sheet, distinct from the
regular evaluation point. The inverse coordinate and transformed
coefficient are regular rational germs at the resulting secant slope.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial

private theorem conic_rational_pullback {K : Type} [RCLike K]
    {p₀ p₁ p₂ x : K} {Y : K → K} (hdisc : p₁^2-4*p₀*p₂ ≠ 0) (hY : Y x ≠ 0)
    (hYd : DifferentiableAt K Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => p₀+p₁*t+p₂*t^2)
    [NeBot (𝓝[≠] x)] (N D : Polynomial K) (hD : D.eval x ≠ 0)
    (terminal : ∀ {v : K} {r : K → K}, RationalGerm v r → ∃ F : K → K, HasDerivAt F (r v) v) :
    ∃ (a b : K) (F : K → K), x ≠ a ∧ b^2 = p₀+p₁*a+p₂*a^2 ∧
      HasDerivAt (fun t => F ((Y t-b)/(t-a))) (N.eval x/D.eval x/Y x) x := by
  have hs' : ∀ᶠ t in 𝓝[≠] x, Y t^2 = p₀+p₁*t+p₂*t^2 := hs.filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,ha'⟩ := (hs'.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] x, t ∈ ({x}ᶜ : Set K))).exists
  have hxa : x ≠ a := fun he => ha' (by simp [he])
  let b := Y a
  let v := (Y x-b)/(x-a)
  have hv : Y x = b+v*(x-a) := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxa)]
    ring
  have hx := hs.self_of_nhds
  have hv₂ := conic_secant_denominator_ne_zero ha hx hv hxa hdisc
  let G (t : K) := t^2-p₂
  let T (t : K) := a+(p₁+2*p₂*a-2*b*t)/G t
  have hT : T v = x := (conic_slope_inverse ha hx hv hxa (sub_ne_zero.mp hv₂)).symm
  have hG : RationalGerm v G := by
    have he : (X^2-C p₂).eval = G := by
      funext t
      simp only [G,eval_sub,eval_pow,eval_X,eval_C]
    rw [← he]
    exact RationalGerm.ofPolynomial _
  have hA : RationalGerm v (fun t => p₁+2*p₂*a-2*b*t) := by
    have he : (C (p₁+2*p₂*a)-C (2*b)*X).eval = (fun t => p₁+2*p₂*a-2*b*t) := by
      funext t
      simp only [eval_sub,eval_mul,eval_X,eval_C]
    rw [← he]
    exact RationalGerm.ofPolynomial _
  have hGv : G v ≠ 0 := hv₂
  have hTg : RationalGerm v T := (RationalGerm.constant a).add (hA.div hG hGv)
  have hr : RationalGerm v (fun t => -2*(N.eval (T t)/D.eval (T t))/G t) :=
    (((hTg.poly_comp N).div (hTg.poly_comp D) (by rw [hT]; exact hD)).const_mul (-2)).div hG hGv
  obtain ⟨F,hF⟩ := terminal hr
  have hQ : HasDerivAt (fun t : K => p₀+p₁*t+p₂*t^2) (p₁+2*p₂*x) x := by
    refine ((((hasDerivAt_id x).const_mul p₁).const_add p₀).fun_add
      (((hasDerivAt_id x).fun_pow 2).const_mul p₂)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, show 2-1=1 by decide, pow_one, mul_one]
    ring
  have hd := hasDerivAt_of_sheet_square hYd.hasDerivAt hQ hY hs
  rw [hT] at hF
  exact ⟨a,b,F,hxa,ha,conic_rational_terminal ha hx hv hxa hY (sub_ne_zero.mp hv₂) hd hF⟩

/-- Real rational differential on a nonsingular line or conic, with its
real sheet. Quadratic partial fractions use the real log and arctangent. -/
theorem real_conic_rational_integral {p₀ p₁ p₂ x : ℝ} {Y : ℝ → ℝ}
    (hdisc : p₁^2-4*p₀*p₂ ≠ 0) (hY : Y x ≠ 0) (hYd : DifferentiableAt ℝ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => p₀+p₁*t+p₂*t^2)
    (N D : Polynomial ℝ) (hD : D.eval x ≠ 0) :
    ∃ (a b : ℝ) (F : ℝ → ℝ), x ≠ a ∧ b^2 = p₀+p₁*a+p₂*a^2 ∧
      HasDerivAt (fun t => F ((Y t-b)/(t-a))) (N.eval x/D.eval x/Y x) x :=
  conic_rational_pullback hdisc hY hYd hs N D hD RationalGerm.real_integral

/-- Complex rational differential on a nonsingular line or conic, with
its complex sheet. Every simple-pole logarithm is based at the local
secant coordinate. -/
theorem complex_conic_rational_integral {p₀ p₁ p₂ x : ℂ} {Y : ℂ → ℂ}
    (hdisc : p₁^2-4*p₀*p₂ ≠ 0) (hY : Y x ≠ 0) (hYd : DifferentiableAt ℂ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => p₀+p₁*t+p₂*t^2)
    (N D : Polynomial ℂ) (hD : D.eval x ≠ 0) :
    ∃ (a b : ℂ) (F : ℂ → ℂ), x ≠ a ∧ b^2 = p₀+p₁*a+p₂*a^2 ∧
      HasDerivAt (fun t => F ((Y t-b)/(t-a))) (N.eval x/D.eval x/Y x) x :=
  conic_rational_pullback hdisc hY hYd hs N D hD RationalGerm.complex_integral

end OSR.RubiExtension.Toolkit
