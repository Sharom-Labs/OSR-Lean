module

public import OSR.RubiExtension.Toolkit.ComplexSplitCubicIntegral
public import OSR.RubiExtension.Toolkit.SplitQuartic
public import OSR.RubiExtension.Toolkit.ReciprocalRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The normalized complex split quartic integral

Move one specified branch to infinity, transport the rational coefficient,
and apply the fixed affine cubic chart. No re-centering is used.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology
open scoped Classical BigOperators

/-- B2 and B3 for the regular split quartic with split denominator
factors. The reciprocal coordinate reverses the differential. A possible
pole at the old infinity is not dropped. -/
theorem complex_split_quartic_hermite_primitive {ι : Type*} {S : Finset ι} {ρ : ι → ℂ}
    {s a b c q x : ℂ} {Y : ℂ → ℂ} (has : a ≠ s) (hbs : b ≠ s) (hcs : c ≠ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : q ≠ 0)
    (hY : Y x ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-s)*(t-a)*(t-b)*(t-c)))
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j) (hx : ∀ i ∈ S, x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial ℂ) :
    let u (t : ℂ) := (t-s)⁻¹
    let Z (v : ℂ) := v^2*Y (s+v⁻¹)
    let a' := (a-s)⁻¹
    let b' := (b-s)⁻¹
    let c' := (c-s)⁻¹
    let q' := q*(s-a)*(s-b)*(s-c)
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    let U := cubicLegendreCoordinate a' b'
    let v := U (u x)
    let k := (b'-a')/(c'-a')
    v ≠ 0 → 1-v ∈ Complex.slitPlane → 1-k*v ∈ Complex.slitPlane →
    (∀ i ∈ T, U (τ i)*(1-U (τ i))*(1-k*U (τ i)) ≠ 0 →
      1-(U (τ i))⁻¹*v ∈ Complex.slitPlane) →
    ∃ (D : ℂ → ℂ) (A B : ℂ) (C : Option ι → ℂ), RationalGerm v D ∧
      HasDerivAt (fun t => -(complexSplitCubicPrimitive T τ C a' b' c' q' (u x) Z D A B (u t)))
        ((N.eval x / ∏ i ∈ S, (x-ρ i)^n i) / Y x) x := by
  intro u Z a' b' c' q' T τ U v k hv hv1 hvk hp
  have hx₀ : x ≠ s := by
    intro he
    have h := hSq.self_of_nhds
    simp [he] at h
    exact hY (he.symm ▸ h)
  have hu₀ : u x ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hx₀)
  have hback : s+(u x)⁻¹ = x := by simp [u]
  have hZ : Z (u x) = (u x)^2*Y x := by dsimp only [Z]; rw [hback]
  have hab' : a' ≠ b' := split_quartic_reciprocal_distinct hab
  have hac' : a' ≠ c' := split_quartic_reciprocal_distinct hac
  have hbc' : b' ≠ c' := split_quartic_reciprocal_distinct hbc
  have hq' : q' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr has.symm))
    (sub_ne_zero.mpr hbs.symm)) (sub_ne_zero.mpr hcs.symm)
  let w (v : ℂ) := s+v⁻¹
  have hw : HasDerivAt w (-((u x)^2)⁻¹) (u x) := (hasDerivAt_inv hu₀).const_add s
  have hu : HasDerivAt u (-(u x)^2) x := by
    have h := (hasDerivAt_inv (sub_ne_zero.mpr hx₀)).comp x ((hasDerivAt_id x).sub_const s)
    simpa [u,inv_pow,Function.comp_def] using h
  let Q (v : ℂ) := q'*((v-a')*(v-b')*(v-c'))
  have hZsq : (fun v => Z v^2) =ᶠ[𝓝 (u x)] Q := by
    have h := hw.continuousAt.eventually (show ∀ᶠ t in 𝓝 (w (u x)), Y t^2 = q*((t-s)*(t-a)*(t-b)*(t-c)) by
      rw [show w (u x) = x from hback]
      exact hSq)
    filter_upwards [h,continuousAt_id.eventually_ne hu₀] with t ht ht₀
    have htₙ : t ≠ 0 := ht₀
    have hws : w t ≠ s := by simp [w,htₙ]
    have he := split_quartic_reciprocal (q := q) hws has hbs hcs
    have ht' : (w t-s)⁻¹ = t := by simp [w]
    dsimp only at he
    rw [ht'] at he
    dsimp only [Z,w] at ht ⊢
    rw [mul_pow, ← pow_mul, ht]
    change t^4*(q*((w t-s)*(w t-a)*(w t-b)*(w t-c))) = Q t
    exact he
  have hZd : DifferentiableAt ℂ Z (u x) := by
    have hY' : DifferentiableAt ℂ Y (w (u x)) := by simpa only [w,hback] using hy
    exact ((differentiableAt_id.pow 2).mul (hY'.comp _ hw.differentiableAt))
  obtain ⟨hτ,hux,M,hM⟩ := reciprocal_split_rational hx₀ hρ hx n N
  have hτ' : Set.InjOn τ ↑T := by
    intro i hi j hj he
    by_contra hij
    exact hτ hi hj hij he
  obtain ⟨D,A,B,C,hD,hF⟩ := complex_split_cubic_hermite_primitive (s := T) (ρ := τ)
    hab' hac' hbc' hq' hZd hZsq hτ' hux (fun i => i.elim N.natDegree n) M hv hv1 hvk hp
  refine ⟨D,A,B,C,hD,((hF.comp x hu).neg).congr_deriv ?_⟩
  rw [hM,hZ]
  field_simp [hu₀,hY]

end OSR.RubiExtension.Toolkit
