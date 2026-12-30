module

public import OSR.RubiExtension.Toolkit.RealSplitCubicIntegral
public import OSR.RubiExtension.Toolkit.SplitQuartic
public import OSR.RubiExtension.Toolkit.ReciprocalRational
import OSR.RubiExtension.Toolkit.SquareNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The normalized real split quartic integral

Move the least branch to infinity, transport the rational coefficient,
and use the sign-specific cubic terminal on the remaining sheet. This is a
coverage lemma for normalized data, not a Rubi dispatch instruction.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology
open scoped Classical BigOperators

/-- B2 and B3 for the regular split quartic with real linear denominator
factors. The reciprocal coordinate reverses the differential. A possible
pole at the old infinity is not dropped. -/
theorem real_split_quartic_hermite_primitive {ι : Type*} {S : Finset ι} {ρ : ι → ℝ}
    {s a b c q x : ℝ} {Y : ℝ → ℝ} (hsa : s < a) (hab : a < b) (hbc : b < c)
    (hY : Y x ≠ 0) (hy : DifferentiableAt ℝ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-s)*(t-a)*(t-b)*(t-c)))
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j) (hx : ∀ i ∈ S, x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial ℝ) :
    let u (t : ℝ) := (t-s)⁻¹
    let Z (v : ℝ) := v^2*Y (s+v⁻¹)
    let a' := (c-s)⁻¹
    let b' := (b-s)⁻¹
    let c' := (a-s)⁻¹
    let q' := q*(s-a)*(s-b)*(s-c)
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    let poles := T.filter fun i => τ i ≠ a' ∧ τ i ≠ b' ∧ τ i ≠ c'
    ∃ (D : ℝ → ℝ) (A B : ℝ) (C : Option ι → ℝ), RationalGerm (u x) D ∧
      HasDerivAt (fun t => -(D (u t)*Z (u t) +
        realSplitCubicPrimitive poles τ C a' b' c' q' (u x) (Z (u x)) A B (u t)))
        ((N.eval x / ∏ i ∈ S, (x-ρ i)^n i) / Y x) x := by
  intro u Z a' b' c' q' T τ poles
  have hx₀ : x ≠ s := by
    intro he
    have h := hSq.self_of_nhds
    simp [he] at h
    exact hY (he.symm ▸ h)
  have hu₀ : u x ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hx₀)
  have hback : s+(u x)⁻¹ = x := by simp [u]
  have hZ : Z (u x) = (u x)^2*Y x := by dsimp only [Z]; rw [hback]
  have hZn : Z (u x) ≠ 0 := hZ ▸ mul_ne_zero (pow_ne_zero 2 hu₀) hY
  have hab' : a' < b' := (inv_lt_inv₀ (sub_pos.mpr ((hsa.trans hab).trans hbc))
    (sub_pos.mpr (hsa.trans hab))).mpr (sub_lt_sub_right hbc s)
  have hbc' : b' < c' := (inv_lt_inv₀ (sub_pos.mpr (hsa.trans hab))
    (sub_pos.mpr hsa)).mpr (sub_lt_sub_right hab s)
  let w (v : ℝ) := s+v⁻¹
  have hw : HasDerivAt w (-((u x)^2)⁻¹) (u x) := (hasDerivAt_inv hu₀).const_add s
  have hu : HasDerivAt u (-(u x)^2) x := by
    have h := (hasDerivAt_inv (sub_ne_zero.mpr hx₀)).comp x ((hasDerivAt_id x).sub_const s)
    simpa [u,inv_pow,Function.comp_def] using h
  let Q (v : ℝ) := q'*((v-a')*(v-b')*(v-c'))
  have hZsq : (fun v => Z v^2) =ᶠ[𝓝 (u x)] Q := by
    have h := hw.continuousAt.eventually (show ∀ᶠ t in 𝓝 (w (u x)), Y t^2 = q*((t-s)*(t-a)*(t-b)*(t-c)) by
      rw [show w (u x) = x from hback]
      exact hSq)
    filter_upwards [h,continuousAt_id.eventually_ne hu₀] with t ht ht₀
    have htₙ : t ≠ 0 := ht₀
    have hws : w t ≠ s := by simp [w,htₙ]
    have he := split_quartic_reciprocal (q := q) hws hsa.ne' (hsa.trans hab).ne' ((hsa.trans hab).trans hbc).ne'
    have ht' : (w t-s)⁻¹ = t := by simp [w]
    dsimp only at he
    rw [ht'] at he
    dsimp only [Z,w] at ht ⊢
    rw [mul_pow, ← pow_mul, ht]
    change t^4*(q*((w t-s)*(w t-a)*(w t-b)*(w t-c))) = Q t
    rw [he]
    dsimp [Q,a',b',c',q']
    ring
  have hZd : DifferentiableAt ℝ Z (u x) := by
    have hY' : DifferentiableAt ℝ Y (w (u x)) := by simpa only [w,hback] using hy
    exact ((differentiableAt_id.pow 2).mul (hY'.comp _ hw.differentiableAt))
  have hQ : HasDerivAt Q (q'*(((u x)-b')*((u x)-c')+((u x)-a')*((u x)-c')+((u x)-a')*((u x)-b'))) (u x) := by
    have h := ((((hasDerivAt_id (u x)).sub_const a').fun_mul ((hasDerivAt_id (u x)).sub_const b')).fun_mul
      ((hasDerivAt_id (u x)).sub_const c')).const_mul q'
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hZ' := hasDerivAt_of_sheet_square hZd.hasDerivAt hQ hZn hZsq
  obtain ⟨hτ,hux,M,hM⟩ := reciprocal_split_rational hx₀ hρ hx n N

  obtain ⟨D,A,B,C,hD,hF⟩ := real_split_cubic_hermite_primitive (s := T) (ρ := τ) hab' hbc' hZn
    hZsq.self_of_nhds hZ' hτ hux (fun i => i.elim N.natDegree n) M
  refine ⟨D,A,B,C,hD,((hF.comp x hu).neg).congr_deriv ?_⟩
  rw [hM,hZ]
  field_simp [hu₀,hY]

end OSR.RubiExtension.Toolkit
