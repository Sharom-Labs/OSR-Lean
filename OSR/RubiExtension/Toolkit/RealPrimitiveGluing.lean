module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

/-! # Matching real local primitives at a monomial zero -/

namespace OSR.RubiExtension.RealPrimitiveGluing

open Filter Set
open scoped Topology Uniformity

/-- Subtract the one-sided limiting constants and join the resulting primitives.
The continuity of the source at the joining point is essential; no jump in the
source is filled by this construction. -/
theorem hasDerivAt_join {a L R : ℝ} {left right source : ℝ → ℝ}
    (hleft : Tendsto left (𝓝[<] a) (𝓝 L))
    (hright : Tendsto right (𝓝[>] a) (𝓝 R))
    (dleft : ∀ᶠ x in 𝓝[<] a, HasDerivAt left (source x) x)
    (dright : ∀ᶠ x in 𝓝[>] a, HasDerivAt right (source x) x)
    (hs : ContinuousAt source a) :
    HasDerivAt (fun x => if x < a then left x - L else if a < x then right x - R else 0)
      (source a) a := by
  let F : ℝ → ℝ := fun x => if x < a then left x - L else if a < x then right x - R else 0
  have Fl : F =ᶠ[𝓝[<] a] fun x => left x - L := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ite_eq_left (show x < a from hx)
  have Fr : F =ᶠ[𝓝[>] a] fun x => right x - R := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ite_eq_right (not_lt_of_ge (le_of_lt hx)) |>.trans (ite_eq_left hx)
  have cl : ContinuousWithinAt F (Iio a) a := by
    change Tendsto F (𝓝[<] a) (𝓝 (F a))
    simpa [F] using (hleft.sub_const L).congr' Fl.symm
  have cr : ContinuousWithinAt F (Ioi a) a := by
    change Tendsto F (𝓝[>] a) (𝓝 (F a))
    simpa [F] using (hright.sub_const R).congr' Fr.symm
  have dl : ∀ᶠ x in 𝓝[<] a, HasDerivAt F (source x) x := by
    filter_upwards [dleft, self_mem_nhdsWithin] with x hd hx
    apply (hd.sub_const L).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_left (show y < a from hy)
  have dr : ∀ᶠ x in 𝓝[>] a, HasDerivAt F (source x) x := by
    filter_upwards [dright, self_mem_nhdsWithin] with x hd hx
    apply (hd.sub_const R).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (ite_eq_right (not_lt_of_ge (le_of_lt hy))).trans (ite_eq_left hy)
  let sl := {x | HasDerivAt F (source x) x} ∩ Iio a
  let sr := {x | HasDerivAt F (source x) x} ∩ Ioi a
  have hl := hasDerivWithinAt_Iic_of_tendsto_deriv
    (s := sl) (fun x hx => hx.1.differentiableAt.differentiableWithinAt)
    (cl.mono inter_subset_right) (inter_mem dl self_mem_nhdsWithin)
    (hs.continuousWithinAt.tendsto.congr' (dl.mono fun _ hx => hx.deriv.symm))
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := sr) (fun x hx => hx.1.differentiableAt.differentiableWithinAt)
    (cr.mono inter_subset_right) (inter_mem dr self_mem_nhdsWithin)
    (hs.continuousWithinAt.tendsto.congr' (dr.mono fun _ hx => hx.deriv.symm))
  have h := hl.union hr
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
  exact h

private theorem exists_tendsto_of_bounded_deriv {a : ℝ} {l : Filter ℝ} [NeBot l]
    {f g : ℝ → ℝ} {s : Set ℝ} {C : NNReal} (ha : l ≤ 𝓝 a) (hmem : s ∈ l)
    (hconv : Convex ℝ s) (hd : ∀ x ∈ s, HasDerivAt f (g x) x)
    (hb : ∀ x ∈ s, ‖g x‖₊ ≤ C) : ∃ v, Tendsto f l (𝓝 v) := by
  have hu : UniformContinuousOn f s := (hconv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hb).uniformContinuousOn
  have hl : l ×ˢ l ≤ 𝓤 ℝ := ((cauchy_nhds (a := a)).mono ha).2
  have hp : l ×ˢ l ≤ 𝓟 (s ×ˢ s) := by
    rw [← prod_principal_principal]
    exact prod_mono (le_principal_iff.mpr hmem) (le_principal_iff.mpr hmem)
  exact cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff'.mpr (hu.mono_left (le_inf hl hp)))

/-- At a regular point, finite one-sided limits need not be proved from the
chart formula. A continuous source bounds its primitives' derivatives on
both sides, so the mean value theorem supplies the limiting constants. -/
theorem exists_hasDerivAt_join {a : ℝ} {left right source : ℝ → ℝ}
    (dleft : ∀ᶠ x in 𝓝[<] a, HasDerivAt left (source x) x)
    (dright : ∀ᶠ x in 𝓝[>] a, HasDerivAt right (source x) x)
    (hs : ContinuousAt source a) :
    ∃ L R : ℝ, Tendsto left (𝓝[<] a) (𝓝 L) ∧ Tendsto right (𝓝[>] a) (𝓝 R) ∧
      HasDerivAt (fun x => if x < a then left x - L else if a < x then right x - R else 0)
        (source a) a := by
  let C := ‖source a‖₊ + 1
  have hb : ∀ᶠ x in 𝓝 a, ‖source x‖₊ ≤ C :=
    hs.nnNorm.tendsto.eventually_le_const (lt_add_of_pos_right _ one_pos)
  obtain ⟨b, hba, hl⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (dleft.and (hb.filter_mono nhdsWithin_le_nhds))
  obtain ⟨c, hac, hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (dright.and (hb.filter_mono nhdsWithin_le_nhds))
  obtain ⟨L, hL⟩ := exists_tendsto_of_bounded_deriv nhdsWithin_le_nhds
    (Ico_mem_nhdsLT hba) (convex_Ico b a) (fun _ hx => (hl hx).1) (fun _ hx => (hl hx).2)
  obtain ⟨R, hR⟩ := exists_tendsto_of_bounded_deriv nhdsWithin_le_nhds
    (Ioc_mem_nhdsGT hac) (convex_Ioc a c) (fun _ hx => (hr hx).1) (fun _ hx => (hr hx).2)
  exact ⟨L, R, hL, hR, hasDerivAt_join hL hR dleft dright hs⟩

/-- Opposite signs of a fixed local primitive can be matched at zero if
applying those signs to the source gives a continuous extension. -/
theorem exists_hasDerivAt_signed_join {F A source : ℝ → ℝ}
    (hF : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt F (A x) x)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℝ), source x = if x < 0 then -A x else A x)
    (hc : ContinuousAt source 0) :
    ∃ L R : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => if t < 0 then -F t - L else if 0 < t then F t - R else 0) (source x) x := by
  have dl : ∀ᶠ x in 𝓝[<] (0 : ℝ), HasDerivAt (fun t => -F t) (source x) x := by
    filter_upwards [hF.filter_mono nhdsWithin_le_nhds, he.filter_mono (nhdsLT_le_nhdsNE 0),
      self_mem_nhdsWithin] with x hx hsrc hxneg
    change x < 0 at hxneg
    rw [hsrc, ite_eq_left hxneg]
    exact HasDerivAt.fun_neg hx
  have dr : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt F (source x) x := by
    filter_upwards [hF.filter_mono nhdsWithin_le_nhds, he.filter_mono (nhdsGT_le_nhdsNE 0),
      self_mem_nhdsWithin] with x hx hsrc hxpos
    change 0 < x at hxpos
    rwa [hsrc, ite_eq_right hxpos.not_gt]
  obtain ⟨L,R,_,_,h⟩ := exists_hasDerivAt_join dl dr hc
  refine ⟨L,R,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp dl, eventually_nhdsWithin_iff.mp dr] with x hl hr
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply HasDerivAt.congr_of_eventuallyEq ((hl hx).sub_const L)
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact ite_eq_left ht
  · exact h
  · apply HasDerivAt.congr_of_eventuallyEq ((hr hx).sub_const R)
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (ite_eq_right ht.not_gt).trans (ite_eq_left ht)

end OSR.RubiExtension.RealPrimitiveGluing
