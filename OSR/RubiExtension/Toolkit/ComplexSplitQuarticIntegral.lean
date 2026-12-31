module

public import OSR.RubiExtension.Toolkit.ComplexSplitCubicIntegral
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.ComplexCubicChartSelection
import OSR.Toolkit.PowerSubstitution
import OSR.RubiExtension.Toolkit.ReciprocalRational
import OSR.RubiExtension.Toolkit.SplitQuartic

@[expose] public section

/-! # The normalized complex split quartic integral

Move one specified branch to infinity, transport the rational coefficient,
and apply the fixed affine cubic chart. No re-centering is used.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology
open scoped Classical BigOperators

theorem complex_reciprocal_quartic_chart {s a b c q x : ℂ} {Y : ℂ → ℂ}
    (has : a ≠ s) (hbs : b ≠ s) (hcs : c ≠ s) (hY : Y x ≠ 0)
    (hy : DifferentiableAt ℂ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-s)*(t-a)*(t-b)*(t-c))) :
    let u (t : ℂ) := (t-s)⁻¹
    let Z (v : ℂ) := v^2*Y (s+v⁻¹)
    let a' := (a-s)⁻¹
    let b' := (b-s)⁻¹
    let c' := (c-s)⁻¹
    let q' := q*(s-a)*(s-b)*(s-c)
    x ≠ s ∧ u x ≠ 0 ∧ Z (u x) = (u x)^2*Y x ∧ HasDerivAt u (-(u x)^2) x ∧
    DifferentiableAt ℂ Z (u x) ∧
    ((fun t => Z t^2) =ᶠ[𝓝 (u x)] fun t => q'*((t-a')*(t-b')*(t-c'))) := by
  intro u Z a' b' c' q'
  have hx₀ : x ≠ s := by
    intro he
    have h := hSq.self_of_nhds
    simp [he] at h
    exact hY (he.symm ▸ h)
  have hu₀ : u x ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hx₀)
  have hback : s+(u x)⁻¹ = x := by simp [u]
  have hZ : Z (u x) = (u x)^2*Y x := by dsimp only [Z]; rw [hback]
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
  exact ⟨hx₀,hu₀,hZ,hu,hZd,hZsq⟩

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
  obtain ⟨hx₀,hu₀,hZ,hu,hZd,hZsq⟩ := complex_reciprocal_quartic_chart has hbs hcs hY hy hSq
  change u x ≠ 0 at hu₀
  change Z (u x) = (u x)^2*Y x at hZ
  change HasDerivAt u (-(u x)^2) x at hu
  have hab' : a' ≠ b' := split_quartic_reciprocal_distinct hab
  have hac' : a' ≠ c' := split_quartic_reciprocal_distinct hac
  have hbc' : b' ≠ c' := split_quartic_reciprocal_distinct hbc
  have hq' : q' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr has.symm))
    (sub_ne_zero.mpr hbs.symm)) (sub_ne_zero.mpr hcs.symm)
  obtain ⟨hτ,hux,M,hM⟩ := reciprocal_split_rational hx₀ hρ hx n N
  have hτ' : Set.InjOn τ ↑T := by
    intro i hi j hj he
    by_contra hij
    exact hτ hi hj hij he
  obtain ⟨D,A,B,C,hD,hF⟩ := complex_split_cubic_hermite_primitive (s := T) (ρ := τ)
    hab' hac' hbc' hq' hZd hZsq hτ' hux (fun i => i.elim N.natDegree n) M hv hv1 hvk hp
  change HasDerivAt _ ((M.eval (u x) / ∏ i ∈ T, (u x-τ i)^i.elim N.natDegree n) / Z (u x))
    (u x) at hF
  refine ⟨D,A,B,C,hD,((HasDerivAt.comp (h := u) x hF hu).fun_neg).congr_deriv ?_⟩
  rw [hM,hZ]
  simp only [mul_neg, neg_neg]
  rw [mul_comm ((u x)^2), ← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 hu₀)]

/-- With branch-supported finite poles, the reciprocal cubic has at most
one nonbranch pole, at the image of old infinity. An ordering is available
if some reciprocal branch passes its pole test. This does not change which
quartic branch is sent to infinity. -/
theorem complex_split_quartic_joint_affine_primitive {ι : Type*} {S : Finset ι} {ρ : ι → ℂ}
    {s a b c q x : ℂ} {Y : ℂ → ℂ} (has : a ≠ s) (hbs : b ≠ s) (hcs : c ≠ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : q ≠ 0)
    (hY : Y x ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-s)*(t-a)*(t-b)*(t-c)))
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j) (hx : ∀ i ∈ S, x ≠ ρ i)
    (hbranch : ∀ i ∈ S, ρ i = s ∨ ρ i = a ∨ ρ i = b ∨ ρ i = c)
    (n : ι → ℕ) (N : Polynomial ℂ) :
    let u (t : ℂ) := (t-s)⁻¹
    let Z (v : ℂ) := v^2*Y (s+v⁻¹)
    let a' := (a-s)⁻¹
    let b' := (b-s)⁻¹
    let c' := (c-s)⁻¹
    let q' := q*(s-a)*(s-b)*(s-c)
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    (∃ A ∈ ({a',b',c'} : Set ℂ), u x/A ∈ Complex.slitPlane) →
    ∃ A B C : ℂ, (∀ t, (t-a')*(t-b')*(t-c') = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ) (R : Option ι → ℂ), RationalGerm (cubicLegendreCoordinate A B (u x)) D ∧
        HasDerivAt (fun t => -(complexSplitCubicPrimitive T τ R A B C q' (u x) Z D F E (u t)))
          ((N.eval x / ∏ i ∈ S, (x-ρ i)^n i) / Y x) x := by
  intro u Z a' b' c' q' T τ hgood
  obtain ⟨hx₀,hu₀,hZ,hu,hZd,hZsq⟩ := complex_reciprocal_quartic_chart has hbs hcs hY hy hSq
  change u x ≠ 0 at hu₀
  change Z (u x) = (u x)^2*Y x at hZ
  change HasDerivAt u (-(u x)^2) x at hu
  have hab' : a' ≠ b' := split_quartic_reciprocal_distinct hab
  have hac' : a' ≠ c' := split_quartic_reciprocal_distinct hac
  have hbc' : b' ≠ c' := split_quartic_reciprocal_distinct hbc
  have hq' : q' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr has.symm))
    (sub_ne_zero.mpr hbs.symm)) (sub_ne_zero.mpr hcs.symm)
  obtain ⟨hτ,hux,M,hM⟩ := reciprocal_split_rational hx₀ hρ hx n N
  have hτ' : Set.InjOn τ ↑T := by
    intro i hi j hj he
    by_contra hij
    exact hτ hi hj hij he
  have hZ₀ : Z (u x) ≠ 0 := hZ ▸ mul_ne_zero (pow_ne_zero 2 hu₀) hY
  have hcut : ∃ A ∈ ({a',b',c'} : Set ℂ), ∀ i ∈ T, τ i ≠ a' → τ i ≠ b' → τ i ≠ c' →
      (τ i-A)/(τ i-u x) ∈ Complex.slitPlane := by
    obtain ⟨A,hA,hsl⟩ := hgood
    refine ⟨A,hA,fun i hi ha hb hc => ?_⟩
    cases i with
    | none =>
      change (0-A)/(0-u x) ∈ Complex.slitPlane
      rw [zero_sub,zero_sub,neg_div_neg_eq, ← inv_div]
      exact OSR.Toolkit.inv_mem_slitPlane hsl
    | some j =>
      obtain ⟨hj,hjs⟩ := Finset.mem_filter.mp (Finset.some_mem_insertNone.mp hi)
      rcases hbranch j hj with hj | hj | hj | hj
      · exact (hjs hj).elim
      · exact (ha (by simp [τ,a',hj])).elim
      · exact (hb (by simp [τ,b',hj])).elim
      · exact (hc (by simp [τ,c',hj])).elim
  obtain ⟨A,B,C,he,D,F,E,R,hD,hF⟩ := complex_split_cubic_joint_affine_primitive (s := T) (ρ := τ)
    hab' hac' hbc' hq' hZ₀ hZd hZsq hτ' hux (fun i => i.elim N.natDegree n) M hcut
  change HasDerivAt _ ((M.eval (u x) / ∏ i ∈ T, (u x-τ i)^i.elim N.natDegree n) / Z (u x))
    (u x) at hF
  refine ⟨A,B,C,he,D,F,E,R,hD,((HasDerivAt.comp (h := u) x hF hu).fun_neg).congr_deriv ?_⟩
  rw [hM,hZ]
  simp only [mul_neg, neg_neg]
  rw [mul_comm ((u x)^2), ← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 hu₀)]

/-- When the rational coefficient has only branch poles and is bounded at
old infinity, a reciprocal chart followed by an affine permutation always
suffices. No third-kind term or joint third-kind cut test is needed. -/
theorem complex_branch_poles_split_quartic_primitive {ι : Type*} {S : Finset ι} {ρ : ι → ℂ}
    {s a b c q x : ℂ} {Y : ℂ → ℂ} (has : a ≠ s) (hbs : b ≠ s) (hcs : c ≠ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : q ≠ 0)
    (hY : Y x ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-s)*(t-a)*(t-b)*(t-c)))
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j) (hx : ∀ i ∈ S, x ≠ ρ i)
    (hbranch : ∀ i ∈ S, ρ i = s ∨ ρ i = a ∨ ρ i = b ∨ ρ i = c)
    (n : ι → ℕ) (N : Polynomial ℂ) (hdeg : N.natDegree ≤ ∑ i ∈ S, n i) :
    let u (t : ℂ) := (t-s)⁻¹
    let Z (v : ℂ) := v^2*Y (s+v⁻¹)
    let a' := (a-s)⁻¹
    let b' := (b-s)⁻¹
    let c' := (c-s)⁻¹
    let q' := q*(s-a)*(s-b)*(s-c)
    ∃ A B C : ℂ, (∀ t, (t-a')*(t-b')*(t-c') = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ), RationalGerm (cubicLegendreCoordinate A B (u x)) D ∧
        HasDerivAt (fun t => -(complexSplitCubicPrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0)
          A B C q' (u x) Z D F E (u t))) ((N.eval x / ∏ i ∈ S, (x-ρ i)^n i) / Y x) x := by
  intro u Z a' b' c' q'
  obtain ⟨hx₀,hu₀,hZ,hu,hZd,hZsq⟩ := complex_reciprocal_quartic_chart has hbs hcs hY hy hSq
  change u x ≠ 0 at hu₀
  change Z (u x) = (u x)^2*Y x at hZ
  change HasDerivAt u (-(u x)^2) x at hu
  have hZ₀ : Z (u x) ≠ 0 := hZ ▸ mul_ne_zero (pow_ne_zero 2 hu₀) hY
  have hq' : q' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr has.symm))
    (sub_ne_zero.mpr hbs.symm)) (sub_ne_zero.mpr hcs.symm)
  let T := (S.filter fun i => ρ i ≠ s).insertNone
  let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
  let H := T.erase none
  let e (i : Option ι) := i.elim 0 n
  obtain ⟨hτ,M,hM⟩ := reciprocal_split_rational_reduced (s := s) hρ n N
  obtain ⟨_,hMx⟩ := hM x hx₀ hx
  simp only [Nat.sub_eq_zero_of_le hdeg] at hMx
  change M.eval (u x) / (∏ i ∈ T, (u x-τ i)^e i) = _ at hMx
  have hprod : (∏ i ∈ H, (u x-τ i)^e i) = ∏ i ∈ T, (u x-τ i)^e i := by
    rw [← Finset.prod_erase_mul T (fun i => (u x-τ i)^e i) (show none ∈ T from Finset.none_mem_insertNone)]
    simp [H,e]
  have hτ' : Set.InjOn τ ↑H := by
    intro i hi j hj he
    by_contra hij
    exact hτ (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hij he
  have hB (i : Option ι) (hi : i ∈ H) : τ i = a' ∨ τ i = b' ∨ τ i = c' := by
    cases i with
    | none => exact (Finset.notMem_erase none T hi).elim
    | some j =>
      obtain ⟨hj,hjs⟩ := Finset.mem_filter.mp (Finset.some_mem_insertNone.mp (Finset.mem_of_mem_erase hi))
      rcases hbranch j hj with he | he | he | he
      · exact (hjs he).elim
      · exact Or.inl (by simp only [τ,Option.elim_some,he,a'])
      · exact Or.inr (Or.inl (by simp only [τ,Option.elim_some,he,b']))
      · exact Or.inr (Or.inr (by simp only [τ,Option.elim_some,he,c']))
  obtain ⟨A,B,C,hABC,D,F,E,hD,hF⟩ := complex_branch_poles_split_cubic_primitive
    (split_quartic_reciprocal_distinct hab) (split_quartic_reciprocal_distinct hac)
    (split_quartic_reciprocal_distinct hbc) hq' hZ₀ hZd hZsq hτ' hB e M
  refine ⟨A,B,C,hABC,D,F,E,hD,((HasDerivAt.comp (h := u) x hF hu).fun_neg).congr_deriv ?_⟩
  rw [hprod,hMx,hZ]
  simp only [mul_neg, neg_neg]
  rw [mul_comm ((u x)^2), ← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 hu₀)]

end OSR.RubiExtension.Toolkit
