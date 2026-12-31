module

public import OSR.RubiExtension.Toolkit.LegendreComplex
import OSR.FractionalPower.InverseFunctions
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.Hypergeometric3F2Calc
import OSR.Toolkit.EllipticPiComplex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Signed first-kind seed for three normalized complex binomials

This is the fixed chart with the third binomial in the denominator of the
arcsine argument. It allows `x=0` and does not move any branch point in
response to a cut test. The correction is a locally constant sign between
the two written sheets, not a splitting of any principal square root.
-/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Heads OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem sqrt_ne_zero {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt t ≠ 0 := by
  intro h
  exact Complex.slitPlane_ne_zero ht (by rw [← SymbolicDerivative.FnC.sqrt_sq t, h, zero_pow two_ne_zero])

private theorem complex_three_radical_kernel {G : ℂ → ℂ → ℂ} {v : ℂ → ℂ} {α β γ x : ℂ}
    (hL : γ-α ∈ Complex.slitPlane)
    (hA : 1+α*x^2 ∈ Complex.slitPlane) (hB : 1+β*x^2 ∈ Complex.slitPlane) (hC : 1+γ*x^2 ∈ Complex.slitPlane)
    (hAC : (1+α*x^2)/(1+γ*x^2) ∈ Complex.slitPlane)
    (hBC : (1+β*x^2)/(1+γ*x^2) ∈ Complex.slitPlane) :
    let A (t : ℂ) := 1+α*t^2
    let B (t : ℂ) := 1+β*t^2
    let C (t : ℂ) := 1+γ*t^2
    let L := γ-α
    let k := (γ-β)/L
    let w (t : ℂ) := ComplexFunctions.sqrt L*t / ComplexFunctions.sqrt (C t)
    let σ (t : ℂ) := C t * ComplexFunctions.sqrt (A t/C t) * ComplexFunctions.sqrt (B t/C t) /
      (ComplexFunctions.sqrt (A t) * ComplexFunctions.sqrt (B t))
    let φ := ComplexFunctions.arcsin (w x)
    (ComplexEllipticFDomain φ k → |φ.re| < Real.pi/2 → Complex.sin φ = w x →
      HasDerivAt (fun z => G z k) (v (w x ^ 2) / ComplexFunctions.sqrt (1-k*w x^2)) φ) →
    HasDerivAt (fun t => σ t * G (ComplexFunctions.arcsin (w t)) k / ComplexFunctions.sqrt L)
      (v (w x^2) / (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (B x) * ComplexFunctions.sqrt (C x))) x := by
  dsimp only
  intro hG
  let A (t : ℂ) := 1+α*t^2
  let B (t : ℂ) := 1+β*t^2
  let C (t : ℂ) := 1+γ*t^2
  let L := γ-α
  let k := (γ-β)/L
  let s := ComplexFunctions.sqrt
  let w (t : ℂ) := s L*t/s (C t)
  let σ (t : ℂ) := C t*s (A t/C t)*s (B t/C t)/(s (A t)*s (B t))
  change HasDerivAt (fun t => σ t * G (ComplexFunctions.arcsin (w t)) k / s L)
    (v (w x^2) / (s (A x)*s (B x)*s (C x))) x
  change A x ∈ Complex.slitPlane at hA
  change B x ∈ Complex.slitPlane at hB
  change C x ∈ Complex.slitPlane at hC
  change A x/C x ∈ Complex.slitPlane at hAC
  change B x/C x ∈ Complex.slitPlane at hBC
  have hL₀ : L ≠ 0 := Complex.slitPlane_ne_zero hL
  have hC₀ : C x ≠ 0 := Complex.slitPlane_ne_zero hC
  have hC₂ : s (C x)^2 = C x := SymbolicDerivative.FnC.sqrt_sq _
  have hw : w x ^ 2 = L*x^2/C x := by
    dsimp [w]
    rw [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq, hC₂]
  have h₁ : 1-w x^2 = A x/C x := by
    rw [hw]
    field_simp [hC₀]
    dsimp [A,C,L]; ring
  have h₂ : 1-k*w x^2 = B x/C x := by
    rw [hw]
    dsimp [k]
    field_simp [hL₀, hC₀]
    dsimp [B,C,L]; ring
  have hCx : HasDerivAt C (2*γ*x) x := by
    convert (((hasDerivAt_id x).fun_pow 2).const_mul γ).const_add 1 using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, show 2-1=1 by decide, pow_one, mul_one]
      ring
  have hsDer (z : ℂ) (hz : z ∈ Complex.slitPlane) : HasDerivAt s (1/(2*s z)) z :=
    (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id z) hz).hasDerivAt
  have hw' : HasDerivAt w (s L/(s (C x))^3) x := by
    refine (((hasDerivAt_id x).const_mul (s L)).fun_div ((hsDer (C x) hC).comp x hCx) (sqrt_ne_zero hC)).congr_deriv ?_
    simp only [id_eq, mul_one]
    change (s L*s (C x)-s L*x*(1/(2*s (C x))*(2*γ*x)))/(s (C x))^2 = _
    field_simp [show s (C x) ≠ 0 from sqrt_ne_zero hC]
    rw [hC₂]; dsimp [C]; ring
  have hwcut : 1-w x^2 ∈ Complex.slitPlane := h₁ ▸ hAC
  have hsin : Complex.sin (ComplexFunctions.arcsin (w x)) = w x :=
    InverseFunctionValueLaws.complex.sin_arcsin (w x) hwcut
  have hdom : ComplexEllipticFDomain (ComplexFunctions.arcsin (w x)) k := by
    refine ⟨?_, fun _ => abs_arcsin_re_lt_pi_div_two hwcut⟩
    rwa [hsin, h₂]
  have hφ := (InverseFunctionDerivativeLaws.complex.arcsin (w x) hwcut
    (Complex.slitPlane_ne_zero hwcut)).comp x hw'
  have hF := (hG hdom (abs_arcsin_re_lt_pi_div_two hwcut) hsin).comp x hφ
  have hCA : ContinuousAt (fun t => A t/C t) x := by
    apply ContinuousAt.div _ _ hC₀ <;> dsimp [A,C] <;> fun_prop
  have hCB : ContinuousAt (fun t => B t/C t) x := by
    apply ContinuousAt.div _ _ hC₀ <;> dsimp [B,C] <;> fun_prop
  have cA : ContinuousAt A x := by dsimp [A]; fun_prop
  have cB : ContinuousAt B x := by dsimp [B]; fun_prop
  have cC : ContinuousAt C x := hCx.continuousAt
  have hσ : ContinuousAt σ x :=
    ((cC.mul ((hsDer _ hAC).continuousAt.comp (f := fun t => A t/C t) hCA)).mul ((hsDer _ hBC).continuousAt.comp (f := fun t => B t/C t) hCB)).div
      (((hsDer _ hA).continuousAt.comp cA).mul ((hsDer _ hB).continuousAt.comp cB))
      (mul_ne_zero (sqrt_ne_zero hA) (sqrt_ne_zero hB))
  have hsσ : ∀ᶠ t in 𝓝 x, σ t = σ x := by
    refine OSR.Toolkit.eventually_eq_of_sq hσ ?_ one_ne_zero
    filter_upwards [cA.eventually (Complex.isOpen_slitPlane.mem_nhds hA), cB.eventually (Complex.isOpen_slitPlane.mem_nhds hB),
      cC.eventually (Complex.isOpen_slitPlane.mem_nhds hC)] with t hA' hB' hC'
    dsimp [σ, s]
    rw [div_pow, mul_pow, mul_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq,
      SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq]
    field_simp [Complex.slitPlane_ne_zero hA', Complex.slitPlane_ne_zero hB', Complex.slitPlane_ne_zero hC']
  refine ((hF.const_mul (σ x)).div_const (s L) |>.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hsσ] with t ht
    rw [ht]
    rfl
  · rw [h₁, h₂]
    change σ x*(v (w x^2)/s (B x/C x)*((s (A x/C x))⁻¹*(s L/(s (C x))^3)))/s L = _
    generalize v (w x^2) = V
    unfold σ
    field_simp [show s L ≠ 0 from sqrt_ne_zero hL, show s (C x) ≠ 0 from sqrt_ne_zero hC,
      show s (A x) ≠ 0 from sqrt_ne_zero hA, show s (B x) ≠ 0 from sqrt_ne_zero hB,
      show s (A x/C x) ≠ 0 from sqrt_ne_zero hAC, show s (B x/C x) ≠ 0 from sqrt_ne_zero hBC]
    linear_combination -V*hC₂

theorem complex_three_radical_first {α β γ x : ℂ}
    (hL : γ-α ∈ Complex.slitPlane)
    (hA : 1+α*x^2 ∈ Complex.slitPlane) (hB : 1+β*x^2 ∈ Complex.slitPlane) (hC : 1+γ*x^2 ∈ Complex.slitPlane)
    (hAC : (1+α*x^2)/(1+γ*x^2) ∈ Complex.slitPlane)
    (hBC : (1+β*x^2)/(1+γ*x^2) ∈ Complex.slitPlane) :
    let A (t : ℂ) := 1+α*t^2
    let B (t : ℂ) := 1+β*t^2
    let C (t : ℂ) := 1+γ*t^2
    let L := γ-α
    let k := (γ-β)/L
    let w (t : ℂ) := ComplexFunctions.sqrt L*t / ComplexFunctions.sqrt (C t)
    let σ (t : ℂ) := C t * ComplexFunctions.sqrt (A t/C t) * ComplexFunctions.sqrt (B t/C t) /
      (ComplexFunctions.sqrt (A t) * ComplexFunctions.sqrt (B t))
    HasDerivAt (fun t => σ t * complexEllipticF (ComplexFunctions.arcsin (w t)) k / ComplexFunctions.sqrt L)
      (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (B x) * ComplexFunctions.sqrt (C x))⁻¹ x := by
  have hd := complex_three_radical_kernel (G := complexEllipticF) (v := fun _ => 1)
    hL hA hB hC hAC hBC (fun hdom _ hsin => by
      simpa [hsin, one_div] using hasDerivAt_complexEllipticF hdom)
  simpa [one_div] using hd

/-- Signed complex second-kind terminal with the sheet of the source radicals. -/
theorem complex_three_radical_second {α β γ x : ℂ}
    (hL : γ-α ∈ Complex.slitPlane)
    (hA : 1+α*x^2 ∈ Complex.slitPlane) (hB : 1+β*x^2 ∈ Complex.slitPlane) (hC : 1+γ*x^2 ∈ Complex.slitPlane)
    (hAC : (1+α*x^2)/(1+γ*x^2) ∈ Complex.slitPlane)
    (hBC : (1+β*x^2)/(1+γ*x^2) ∈ Complex.slitPlane) (hk : γ ≠ β) :
    let A (t : ℂ) := 1+α*t^2
    let B (t : ℂ) := 1+β*t^2
    let C (t : ℂ) := 1+γ*t^2
    let L := γ-α
    let k := (γ-β)/L
    let w (t : ℂ) := ComplexFunctions.sqrt L*t / ComplexFunctions.sqrt (C t)
    let σ (t : ℂ) := C t * ComplexFunctions.sqrt (A t/C t) * ComplexFunctions.sqrt (B t/C t) /
      (ComplexFunctions.sqrt (A t) * ComplexFunctions.sqrt (B t))
    HasDerivAt (fun t => σ t * ((complexEllipticF (ComplexFunctions.arcsin (w t)) k -
        complexEllipticE (ComplexFunctions.arcsin (w t)) k)/k) / ComplexFunctions.sqrt L)
      (w x^2 / (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (B x) * ComplexFunctions.sqrt (C x))) x := by
  refine complex_three_radical_kernel (G := fun φ k => (complexEllipticF φ k - complexEllipticE φ k)/k)
    (v := id) hL hA hB hC hAC hBC (fun hdom _ hsin => ?_)
  refine (((hasDerivAt_complexEllipticF hdom).fun_sub (hasDerivAt_complexEllipticE hdom.1)).div_const _).congr_deriv ?_
  rw [hsin]
  have hk₀ : (γ-β)/(γ-α) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hk) (Complex.slitPlane_ne_zero hL)
  have hp := hdom.1
  rw [hsin] at hp
  generalize (fun t : ℂ => ComplexFunctions.sqrt (γ-α)*t/ComplexFunctions.sqrt (1+γ*t^2)) x = u at hp ⊢
  generalize (γ-β)/(γ-α) = k at hp hk₀ ⊢
  generalize hs : ComplexFunctions.sqrt (1-k*u^2) = s
  have hsn : s ≠ 0 := hs ▸ sqrt_ne_zero hp
  have hsq : s^2 = 1-k*u^2 := hs ▸ SymbolicDerivative.FnC.sqrt_sq _
  simp only [id_eq]
  field_simp [hsn, hk₀]
  rw [hsq]
  ring

/-- Signed complex third-kind terminal. The extra pole factor must satisfy
its own principal cut test, independently of the three radical tests. -/
theorem complex_three_radical_third {α β γ x n : ℂ}
    (hL : γ-α ∈ Complex.slitPlane)
    (hA : 1+α*x^2 ∈ Complex.slitPlane) (hB : 1+β*x^2 ∈ Complex.slitPlane) (hC : 1+γ*x^2 ∈ Complex.slitPlane)
    (hAC : (1+α*x^2)/(1+γ*x^2) ∈ Complex.slitPlane)
    (hBC : (1+β*x^2)/(1+γ*x^2) ∈ Complex.slitPlane)
    (hp : 1-n*(ComplexFunctions.sqrt (γ-α)*x/ComplexFunctions.sqrt (1+γ*x^2))^2 ∈ Complex.slitPlane) :
    let A (t : ℂ) := 1+α*t^2
    let B (t : ℂ) := 1+β*t^2
    let C (t : ℂ) := 1+γ*t^2
    let L := γ-α
    let k := (γ-β)/L
    let w (t : ℂ) := ComplexFunctions.sqrt L*t / ComplexFunctions.sqrt (C t)
    let σ (t : ℂ) := C t * ComplexFunctions.sqrt (A t/C t) * ComplexFunctions.sqrt (B t/C t) /
      (ComplexFunctions.sqrt (A t) * ComplexFunctions.sqrt (B t))
    HasDerivAt (fun t => σ t * complexEllipticPi n (ComplexFunctions.arcsin (w t)) k / ComplexFunctions.sqrt L)
      ((1-n*w x^2)⁻¹ / (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (B x) * ComplexFunctions.sqrt (C x))) x := by
  refine complex_three_radical_kernel (G := complexEllipticPi n) (v := fun u => (1-n*u)⁻¹)
    hL hA hB hC hAC hBC (fun hdom hφ hsin => ?_)
  have hπ : ComplexEllipticPiDomain n _ _ := ⟨hdom.1, by rwa [hsin], fun _ => hφ⟩
  refine (hasDerivAt_complexEllipticPi hπ).congr_deriv ?_
  rw [hsin]
  simp only [mul_inv, div_eq_mul_inv]

/-- The second-kind head alone, with the quotient of two normalized
radicands as weight. In particular this does not divide by the modulus. -/
theorem complex_three_radical_elliptic_e {α β γ x : ℂ}
    (hL : γ-α ∈ Complex.slitPlane)
    (hA : 1+α*x^2 ∈ Complex.slitPlane) (hB : 1+β*x^2 ∈ Complex.slitPlane) (hC : 1+γ*x^2 ∈ Complex.slitPlane)
    (hAC : (1+α*x^2)/(1+γ*x^2) ∈ Complex.slitPlane)
    (hBC : (1+β*x^2)/(1+γ*x^2) ∈ Complex.slitPlane) :
    let A (t : ℂ) := 1+α*t^2
    let B (t : ℂ) := 1+β*t^2
    let C (t : ℂ) := 1+γ*t^2
    let L := γ-α
    let k := (γ-β)/L
    let w (t : ℂ) := ComplexFunctions.sqrt L*t / ComplexFunctions.sqrt (C t)
    let σ (t : ℂ) := C t * ComplexFunctions.sqrt (A t/C t) * ComplexFunctions.sqrt (B t/C t) /
      (ComplexFunctions.sqrt (A t) * ComplexFunctions.sqrt (B t))
    HasDerivAt (fun t => σ t * complexEllipticE (ComplexFunctions.arcsin (w t)) k / ComplexFunctions.sqrt L)
      ((B x/C x) / (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (B x) * ComplexFunctions.sqrt (C x))) x := by
  have hd := complex_three_radical_kernel (G := complexEllipticE) (v := fun u => 1-((γ-β)/(γ-α))*u)
    hL hA hB hC hAC hBC (fun hdom _ hsin => by
      refine (hasDerivAt_complexEllipticE hdom.1).congr_deriv ?_
      rw [hsin]
      have hd := hdom.1
      rw [hsin] at hd
      generalize hz : 1-((γ-β)/(γ-α))*(ComplexFunctions.sqrt (γ-α)*x/ComplexFunctions.sqrt (1+γ*x^2))^2 = z
      have hn : ComplexFunctions.sqrt z ≠ 0 := hz ▸ sqrt_ne_zero hd
      exact (eq_div_iff hn).mpr (by rw [← sq, SymbolicDerivative.FnC.sqrt_sq]))
  refine hd.congr_deriv ?_
  congr 1
  rw [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq]
  field_simp [Complex.slitPlane_ne_zero hL, Complex.slitPlane_ne_zero hC]
  ring

end OSR.RubiExtension.Toolkit
