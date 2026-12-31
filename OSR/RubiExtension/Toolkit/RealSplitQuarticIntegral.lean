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
theorem real_split_quartic_hermite_primitive_uniform {ι : Type*} {S : Finset ι} {ρ : ι → ℝ}
    {s a b c q : ℝ} (hsa : s < a) (hab : a < b) (hbc : b < c) (hq : q ≠ 0)
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j)
    (n : ι → ℕ) (N : Polynomial ℝ) :
    let u (t : ℝ) := (t-s)⁻¹
    let a' := (c-s)⁻¹
    let b' := (b-s)⁻¹
    let c' := (a-s)⁻¹
    let q' := q*(s-a)*(s-b)*(s-c)
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    let poles := T.filter fun i => τ i ≠ a' ∧ τ i ≠ b' ∧ τ i ≠ c'
    ∃ (D : ℝ → ℝ) (A B : ℝ) (C : Option ι → ℝ),
      ∀ {Y : ℝ → ℝ} {x : ℝ}, Y x ≠ 0 → DifferentiableAt ℝ Y x →
        ((fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-s)*(t-a)*(t-b)*(t-c))) →
        (∀ i ∈ S, x ≠ ρ i) →
        let Z (v : ℝ) := v^2*Y (s+v⁻¹)
        RationalGerm (u x) D ∧
      HasDerivAt (fun t => -(D (u t)*Z (u t) +
        realSplitCubicPrimitive poles τ C a' b' c' q' (u x) (Z (u x)) A B (u t)))
        ((N.eval x / ∏ i ∈ S, (x-ρ i)^n i) / Y x) x := by
  intro u a' b' c' q' T τ poles
  have hab' : a' < b' := (inv_lt_inv₀ (sub_pos.mpr ((hsa.trans hab).trans hbc))
    (sub_pos.mpr (hsa.trans hab))).mpr (sub_lt_sub_right hbc s)
  have hbc' : b' < c' := (inv_lt_inv₀ (sub_pos.mpr (hsa.trans hab))
    (sub_pos.mpr hsa)).mpr (sub_lt_sub_right hab s)
  have hq' : q' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr hsa.ne))
    (sub_ne_zero.mpr (hsa.trans hab).ne)) (sub_ne_zero.mpr ((hsa.trans hab).trans hbc).ne)
  obtain ⟨hτ,M,hM⟩ := reciprocal_split_rational_uniform (s := s) hρ n N
  obtain ⟨D,A,B,C,hF⟩ := real_split_cubic_hermite_primitive_uniform (s := T) (ρ := τ) hab' hbc' hq' hτ
    (fun i => i.elim N.natDegree n) M
  refine ⟨D,A,B,C,?_⟩
  intro Y x hY hy hSq hx Z
  have hx₀ : x ≠ s := by
    intro he
    have h := hSq.self_of_nhds
    simp [he] at h
    exact hY (he.symm ▸ h)
  have hu₀ : u x ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hx₀)
  have hback : s+(u x)⁻¹ = x := by simp [u]
  have hZ : Z (u x) = (u x)^2*Y x := by dsimp only [Z]; rw [hback]
  have hZn : Z (u x) ≠ 0 := hZ ▸ mul_ne_zero (pow_ne_zero 2 hu₀) hY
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
  obtain ⟨hux,hMx⟩ := hM x hx₀ hx
  obtain ⟨hD,hFx⟩ := hF hZn hZsq.self_of_nhds hZ' hux
  refine ⟨hD,((hFx.comp x hu).neg).congr_deriv ?_⟩
  rw [hMx,hZ]
  field_simp [hu₀,hY]

/-- Use a fixed reciprocal chart near the square-map endpoint. The least
root may be zero: the reciprocal coordinate may diverge as `t → 0+`,
but the side of the middle root and the sheet orientation are fixed. -/
theorem real_split_quartic_hermite_right_zero {ι : Type*} {S : Finset ι} {ρ : ι → ℝ}
    {s a b c q : ℝ} {Y : ℝ → ℝ} (hsa : s < a) (hab : a < b) (hbc : b < c)
    (hs₀ : s ≤ 0) (hq : q ≠ 0) (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j)
    (hY : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Y t ∧ DifferentiableAt ℝ Y t ∧
      ((fun v => Y v^2) =ᶠ[𝓝 t] fun v => q*((v-s)*(v-a)*(v-b)*(v-c))) ∧ ∀ i ∈ S, t ≠ ρ i)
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
    ∃ (w : ℝ) (D : ℝ → ℝ) (A B : ℝ) (C : Option ι → ℝ), 0 < w ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        HasDerivAt (fun v => -(D (u v)*Z (u v) +
          realSplitCubicPrimitive poles τ C a' b' c' q' (u w) (Z (u w)) A B (u v)))
          ((N.eval t / ∏ i ∈ S, (t-ρ i)^n i) / Y t) t := by
  intro u Z a' b' c' q' T τ poles
  have hab' : a' < b' := (inv_lt_inv₀ (sub_pos.mpr ((hsa.trans hab).trans hbc))
    (sub_pos.mpr (hsa.trans hab))).mpr (sub_lt_sub_right hbc s)
  have hbc' : b' < c' := (inv_lt_inv₀ (sub_pos.mpr (hsa.trans hab))
    (sub_pos.mpr hsa)).mpr (sub_lt_sub_right hab s)
  have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), (u t < b' ↔ b ≤ 0) ∧ (b' < u t ↔ 0 < b) := by
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have he {t : ℝ} (ht : 0 < t) : (u t < b' ↔ b < t) ∧ (b' < u t ↔ t < b) := by
      have h₁ := sub_pos.mpr (hs₀.trans_lt ht)
      have h₂ := sub_pos.mpr (hsa.trans hab)
      exact ⟨(inv_lt_inv₀ h₁ h₂).trans (sub_lt_sub_iff_right s), (inv_lt_inv₀ h₂ h₁).trans (sub_lt_sub_iff_right s)⟩
    by_cases hb : 0 < b
    · have h : ∀ᶠ t in 𝓝 (0 : ℝ), t < b := Iio_mem_nhds hb
      filter_upwards [ht,h.filter_mono nhdsWithin_le_nhds] with t ht ht'
      exact ⟨(he ht).1.trans (iff_of_false ht'.not_gt hb.not_ge), (he ht).2.trans (iff_of_true ht' hb)⟩
    · have h := le_of_not_gt hb
      filter_upwards [ht] with t ht
      have hbt := h.trans_lt ht
      exact ⟨(he ht).1.trans (iff_of_true hbt h), (he ht).2.trans (iff_of_false hbt.not_gt hb)⟩
  have hZ (t : ℝ) (ht : 0 < t) (hYt : 0 < Y t)
      (hSq : Y t^2 = q*((t-s)*(t-a)*(t-b)*(t-c))) :
      0 < Z (u t) ∧ Z (u t)^2 = q'*((u t-a')*(u t-b')*(u t-c')) := by
    have hts := (hs₀.trans_lt ht).ne'
    have hbck : s+(u t)⁻¹ = t := by simp [u]
    have he : Z (u t) = (u t)^2 * Y t := by dsimp only [Z]; rw [hbck]
    refine ⟨he ▸ mul_pos (sq_pos_of_ne_zero (inv_ne_zero (sub_ne_zero.mpr hts))) hYt,?_⟩
    rw [he, mul_pow, ← pow_mul, hSq]
    have h := split_quartic_reciprocal (q := q) hts hsa.ne' (hsa.trans hab).ne' (hsa.trans hab |>.trans hbc).ne'
    dsimp only [q',u,a',b',c'] at h ⊢
    linear_combination h
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨w,hw,hW,hWS⟩ := (ht.and (hY.and hside)).exists
  have hZw := hZ w hw hW.1 hW.2.2.1.self_of_nhds
  obtain ⟨D,A,B,C,h⟩ := real_split_quartic_hermite_primitive_uniform hsa hab hbc hq hρ n N
  refine ⟨w,D,A,B,C,hw,?_⟩
  filter_upwards [ht,hY,hside] with t ht htY htS
  have hZt := hZ t ht htY.1 htY.2.2.1.self_of_nhds
  have he := real_split_cubic_same_anchor_scale poles τ C A B hab' hbc' hZt.1.ne' hZw.1.ne'
    hZt.2 hZw.2 ⟨htS.1.trans hWS.1.symm,htS.2.trans hWS.2.symm⟩ (iff_of_true hZt.1 hZw.1)
  have hd := (h htY.1.ne' htY.2.1 htY.2.2.1 htY.2.2.2).2
  change HasDerivAt (fun v => -(D (u v)*Z (u v) +
      realSplitCubicPrimitive poles τ C a' b' c' q' (u t) (Z (u t)) A B (u v))) _ t at hd
  rw [he] at hd
  exact hd

/-- Specialize the reciprocal transport and reduction at the regular point. -/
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
  have hq : q ≠ 0 := by
    intro hz
    have h := hSq.self_of_nhds
    simp only [hz, zero_mul] at h
    exact (pow_ne_zero 2 hY) h
  obtain ⟨D,A,B,C,h⟩ := real_split_quartic_hermite_primitive_uniform hsa hab hbc hq hρ n N
  exact ⟨D,A,B,C,h hY hy hSq hx⟩

end OSR.RubiExtension.Toolkit
