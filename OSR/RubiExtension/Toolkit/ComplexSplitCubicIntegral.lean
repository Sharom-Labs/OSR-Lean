module

public import OSR.RubiExtension.Toolkit.LegendreComplex
public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.ComplexLegendreReduction
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions

@[expose] public section

/-! # Fixed affine chart for the complex split cubic

The three chosen branch points become `0, 1, 1/k`. This is a pullback
through that chart, with its cut conditions stated explicitly; it does
not assert joint chart existence.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial OSR.Heads OSR.FractionalPower
open scoped BigOperators

noncomputable abbrev cubicLegendreCoordinate (a b t : ℂ) : ℂ := (t-a)/(b-a)

private theorem cubic_affine_factor {a b t r : ℂ} (hab : a ≠ b) :
    t-r = (b-a)*(cubicLegendreCoordinate a b t-cubicLegendreCoordinate a b r) := by
  unfold cubicLegendreCoordinate
  field_simp [sub_ne_zero.mpr hab.symm]
  ring

private theorem cubic_affine_square {a b c q t : ℂ} (hab : a ≠ b) (hac : a ≠ c) :
    let u := cubicLegendreCoordinate a b t
    let k := (b-a)/(c-a)
    q*((t-a)*(t-b)*(t-c)) = (q*(b-a)^2*(c-a))*(u*(1-u)*(1-k*u)) := by
  dsimp [cubicLegendreCoordinate]
  field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hac.symm]
  ring

/-- Algebraic boundary plus the three usual elliptic heads in a fixed
Legendre chart, based at the regular source point `x`. -/
noncomputable def complexSplitCubicPrimitive {ι : Type*} (s : Finset ι) (ρ r : ι → ℂ)
    (a b c q x : ℂ) (Y B : ℂ → ℂ) (A E t : ℂ) : ℂ :=
  let U := cubicLegendreCoordinate a b
  let u := U x
  let k := (b-a)/(c-a)
  let τ := fun i => U (ρ i)
  let L := ComplexFunctions.sqrt (q*(b-a)^2*(c-a))
  let w (z : ℂ) := ComplexFunctions.sqrt u * ComplexFunctions.sqrt (z/u)
  let σ := complexLegendreRoot w k u / (Y x/L)
  ((b-a)/L)*(B (U t)*(Y t/L) + σ*(
        2*A*complexEllipticF (complexAmplitude w (U t)) k +
        (2*E/k)*(complexEllipticF (complexAmplitude w (U t)) k -
          complexEllipticE (complexAmplitude w (U t)) k) +
        ∑ i ∈ s, if r i = 0 then 0 else (-2*r i/τ i)*
          complexEllipticPi (τ i)⁻¹ (complexAmplitude w (U t)) k))

/-- Complex B2 and B3 on a specified affine chart of a split cubic. The
source sheet is retained by a constant scaling, and all denominator roots
are transported by the same affine coordinate. Only nonbranch poles
need the third-kind cut condition. -/
theorem complex_split_cubic_hermite_primitive_with_residues {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    {a b c q x : ℂ} {Y : ℂ → ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : q ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)))
    (hρ : Set.InjOn ρ ↑s) (hx : ∀ i ∈ s, x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial ℂ) :
    let U := cubicLegendreCoordinate a b
    let u := U x
    let k := (b-a)/(c-a)
    let τ := fun i => U (ρ i)
    u ≠ 0 → 1-u ∈ Complex.slitPlane → 1-k*u ∈ Complex.slitPlane →
    (∀ i ∈ s, τ i*(1-τ i)*(1-k*τ i) ≠ 0 → 1-(τ i)⁻¹*u ∈ Complex.slitPlane) →
    ∃ (B : ℂ → ℂ) (A E : ℂ) (r : ι → ℂ), RationalGerm u B ∧
      (∀ i ∈ s, r i ≠ 0 → τ i*(1-τ i)*(1-k*τ i) ≠ 0) ∧
      HasDerivAt (complexSplitCubicPrimitive s ρ r a b c q x Y B A E)
        (N.eval x / (∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  classical
  intro U u k τ h0 h1 hk hp
  let d := b-a
  let L := ComplexFunctions.sqrt (q*d^2*(c-a))
  let V (t : ℂ) := a+d*t
  let Z (t : ℂ) := Y (V t)/L
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : c-a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hL2 : L^2 = q*d^2*(c-a) := OSR.SymbolicDerivative.FnC.sqrt_sq _
  have hL : L ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp (hL2 ▸
    mul_ne_zero (mul_ne_zero hq (pow_ne_zero _ hd)) hc)
  have hUV (t : ℂ) : U (V t) = t := by
    change (a+d*t-a)/d = t
    field_simp [hd]
    ring
  have hVU (t : ℂ) : V (U t) = t := by
    change a+d*((t-a)/d) = t
    field_simp [hd]
    ring
  have hV : HasDerivAt V d u := by
    simpa [V, add_comm] using ((hasDerivAt_id u).const_mul d).add_const a
  have hU : HasDerivAt U d⁻¹ x := by
    simpa [U,u,d,cubicLegendreCoordinate] using ((hasDerivAt_id x).sub_const a).div_const d
  have hZdiff : DifferentiableAt ℂ Z u :=
    ((show DifferentiableAt ℂ Y (V u) by rw [hVU x]; exact hy).comp u hV.differentiableAt).div_const L
  have hZsq : (fun t => Z t^2) =ᶠ[𝓝 u] fun t => t*(1-t)*(1-k*t) := by
    have hVlim : Tendsto V (𝓝 u) (𝓝 x) := by
      simpa only [show V u = x from hVU x] using hV.continuousAt.tendsto
    filter_upwards [hVlim.eventually hs] with t ht
    have he := cubic_affine_square (q := q) (t := V t) hab hac
    change _ = (q*d^2*(c-a))*(U (V t)*(1-U (V t))*(1-k*U (V t))) at he
    change (Y (V t)/L)^2 = _
    rw [div_pow, ht, he, hUV, ← hL2, mul_div_cancel_left₀ _ (pow_ne_zero _ hL)]
  have hZ : Z u ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp (hZsq.eq_of_nhds ▸
    mul_ne_zero (mul_ne_zero h0 (Complex.slitPlane_ne_zero h1)) (Complex.slitPlane_ne_zero hk))
  have hQ : HasDerivAt (fun t : ℂ => t*(1-t)*(1-k*t)) (1-2*(1+k)*u+3*k*u^2) u := by
    refine (((hasDerivAt_id u).fun_mul ((hasDerivAt_id u).const_sub 1)).fun_mul
      (((hasDerivAt_id u).const_mul k).const_sub 1)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hZd := hasDerivAt_of_sheet_square hZdiff.hasDerivAt hQ hZ hZsq
  have hk0 : k ≠ 0 := div_ne_zero hd hc
  have hk1 : k ≠ 1 := by
    intro h
    exact hbc (sub_left_inj.mp ((div_eq_one_iff_eq hc).mp h))
  have hτ : Set.InjOn τ ↑s := fun i hi j hj eq => hρ hi hj <| by
    have h := congrArg V eq
    simpa only [τ,hVU] using h
  have hxu : ∀ i ∈ s, u ≠ τ i := fun i hi eq => hx i hi <| by
    have h := congrArg V eq
    simpa only [τ,u,hVU] using h
  let M := C (d^(∑ i ∈ s, n i))⁻¹ * N.comp (C a+C d*X)
  have hm : M.eval u / (∏ i ∈ s, (u-τ i)^n i) = N.eval x / (∏ i ∈ s, (x-ρ i)^n i) := by
    have hD : (∏ i ∈ s, (x-ρ i)^n i) = d^(∑ i ∈ s, n i)*(∏ i ∈ s, (u-τ i)^n i) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, ← cubic_affine_factor hab]
    rw [hD, div_mul_eq_div_div]
    simp only [M, eval_mul, eval_C, eval_comp, eval_add, eval_X, ← show V u = x from hVU x]
    change _ = (N.eval (a+d*u) / _) / _
    simp only [div_eq_mul_inv]
    ring
  obtain ⟨B,A,E,r,hB,hr,hF⟩ := complex_legendre_rational_terminal h0 h1 hk hk0 hk1
    hZsq.eq_of_nhds hZd hτ hxu hp n M
  refine ⟨B,A,E,r,hB,hr,?_⟩
  rw [hm] at hF
  have h := (hF.comp x hU).const_mul (d/L)
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [complexSplitCubicPrimitive,Function.comp_apply,Z,hVU,u]
    rfl
  · change d/L*((N.eval x / (∏ i ∈ s, (x-ρ i)^n i) / (Y (V u)/L))*d⁻¹) = _
    rw [show V u = x from hVU x]
    have hY : Y x ≠ 0 := by intro he; exact hZ (by simp [Z, show V u = x from hVU x, he])
    field_simp [hd,hL,hY]

/-- Fixed affine cubic primitive when the caller does not need the
support of the third-kind residues. -/
theorem complex_split_cubic_hermite_primitive {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    {a b c q x : ℂ} {Y : ℂ → ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : q ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)))
    (hρ : Set.InjOn ρ ↑s) (hx : ∀ i ∈ s, x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial ℂ) :
    let U := cubicLegendreCoordinate a b
    let u := U x
    let k := (b-a)/(c-a)
    let τ := fun i => U (ρ i)
    u ≠ 0 → 1-u ∈ Complex.slitPlane → 1-k*u ∈ Complex.slitPlane →
    (∀ i ∈ s, τ i*(1-τ i)*(1-k*τ i) ≠ 0 → 1-(τ i)⁻¹*u ∈ Complex.slitPlane) →
    ∃ (B : ℂ → ℂ) (A E : ℂ) (r : ι → ℂ), RationalGerm u B ∧
      HasDerivAt (complexSplitCubicPrimitive s ρ r a b c q x Y B A E)
        (N.eval x / (∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  intro U u k τ h0 h1 hk hp
  obtain ⟨B,A,E,r,hB,_,hF⟩ := complex_split_cubic_hermite_primitive_with_residues
    hab hac hbc hq hy hs hρ hx n N h0 h1 hk hp
  exact ⟨B,A,E,r,hB,hF⟩

/-- No third-kind head remains if every listed residue is zero. -/
theorem complex_split_cubic_primitive_eq_empty {ι : Type*} {s : Finset ι} {ρ r : ι → ℂ}
    {a b c q x : ℂ} {Y B : ℂ → ℂ} {A E : ℂ} (h : ∀ i ∈ s, r i = 0) :
    complexSplitCubicPrimitive s ρ r a b c q x Y B A E =
      complexSplitCubicPrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0) a b c q x Y B A E := by
  classical
  funext t
  simp only [complexSplitCubicPrimitive, Finset.sum_empty]
  rw [Finset.sum_eq_zero (s := s) fun i hi => by simp [h i hi]]

end OSR.RubiExtension.Toolkit
