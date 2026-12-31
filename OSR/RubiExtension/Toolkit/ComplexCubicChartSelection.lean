module

public import OSR.RubiExtension.Toolkit.ComplexSplitCubicIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.PowerSubstitution

@[expose] public section

/-! # Selecting the zero of a complex affine cubic chart -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial
open scoped BigOperators

/-- A cut at `r` points away from the zero `a` of the affine chart.
A regular point on that ray would be strictly closer to `r` than to `a`. -/
theorem complex_affine_cut_slit_of_nearest {a r x : ℂ} (har : a ≠ r)
    (h : ‖x-a‖ ≤ ‖x-r‖) : (1-(x-a)/(r-a)) ∈ Complex.slitPlane := by
  let z := 1-(x-a)/(r-a)
  change z ∈ Complex.slitPlane
  by_contra hs
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hs
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hs.2])
  have hr := sub_ne_zero.mpr har.symm
  have h₁ : x-a = ((1-z.re : ℝ) : ℂ)*(r-a) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← hz]
    dsimp [z]
    field_simp [hr]
    ring

  have h₂ : x-r = ((-z.re : ℝ) : ℂ)*(r-a) := by
    rw [Complex.ofReal_neg, ← hz]
    dsimp [z]
    field_simp [hr]
    ring
  rw [h₁,h₂,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hs.1]),Real.norm_of_nonneg (neg_nonneg.mpr hs.1)] at h
  exact (not_le_of_gt (norm_pos_iff.mpr hr)) (by linarith)

/-- For fixed distinct cubic roots the zero of the chart can always be
chosen so both algebraic Legendre cuts are avoided. A nonbranch pole
needs an additional check, which this lemma deliberately does not omit. -/
theorem complex_split_cubic_affine_chart_exists {a b c x : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    ∃ A B C : ℂ, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ (∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) ∧
      cubicLegendreCoordinate A B x ≠ 0 ∧
      1-cubicLegendreCoordinate A B x ∈ Complex.slitPlane ∧
      1-((B-A)/(C-A))*cubicLegendreCoordinate A B x ∈ Complex.slitPlane := by
  have cuts {A B C : ℂ} (hAB : A ≠ B) (hAC : A ≠ C) (hxA : x ≠ A)
      (hb : ‖x-A‖ ≤ ‖x-B‖) (hc : ‖x-A‖ ≤ ‖x-C‖) :
      cubicLegendreCoordinate A B x ≠ 0 ∧
      1-cubicLegendreCoordinate A B x ∈ Complex.slitPlane ∧
      1-((B-A)/(C-A))*cubicLegendreCoordinate A B x ∈ Complex.slitPlane := by
    refine ⟨div_ne_zero (sub_ne_zero.mpr hxA) (sub_ne_zero.mpr hAB.symm),
      complex_affine_cut_slit_of_nearest hAB hb, ?_⟩
    have h : ((B-A)/(C-A))*cubicLegendreCoordinate A B x = (x-A)/(C-A) := by
      dsimp [cubicLegendreCoordinate]
      field_simp [sub_ne_zero.mpr hAB.symm]
    rw [h]
    exact complex_affine_cut_slit_of_nearest hAC hc
  by_cases hmin : ‖x-a‖ ≤ ‖x-b‖ ∧ ‖x-a‖ ≤ ‖x-c‖
  · exact ⟨a,b,c,hab,hac,hbc,fun _ => rfl,cuts hab hac hxa hmin.1 hmin.2⟩
  by_cases hbc' : ‖x-b‖ ≤ ‖x-c‖
  · have hba : ‖x-b‖ ≤ ‖x-a‖ := le_of_not_ge fun h => hmin ⟨h,h.trans hbc'⟩
    exact ⟨b,a,c,hab.symm,hbc,hac,fun _ => by ring,cuts hab.symm hbc hxb hba hbc'⟩
  · have hcb := le_of_not_ge hbc'
    have hca : ‖x-c‖ ≤ ‖x-a‖ := le_of_not_ge fun h => hmin ⟨h.trans hcb,h⟩
    exact ⟨c,a,b,hac.symm,hbc.symm,hab,fun _ => by ring,cuts hac.symm hbc.symm hxc hca hcb⟩

/-- The cut test for a nonbranch pole is independent of the choice of the
branch mapped to `1`. If the zero branch is nearest among both the branch
points and the poles, all the third-kind cut tests also hold. -/
theorem complex_affine_pole_cut_slit_of_nearest {a b r x : ℂ} (hab : a ≠ b) (har : a ≠ r)
    (h : ‖x-a‖ ≤ ‖x-r‖) :
    1-(cubicLegendreCoordinate a b r)⁻¹*cubicLegendreCoordinate a b x ∈ Complex.slitPlane := by
  have hr : r-a ≠ 0 := sub_ne_zero.mpr har.symm
  have hb : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have he : (cubicLegendreCoordinate a b r)⁻¹*cubicLegendreCoordinate a b x = (x-a)/(r-a) := by
    dsimp [cubicLegendreCoordinate]
    rw [inv_div]
    field_simp [hr,hb]
  rw [he]
  exact complex_affine_cut_slit_of_nearest har h

private theorem complex_affine_cut_segment {a r x : ℂ} (har : a ≠ r)
    (h : ¬ (1-(x-a)/(r-a)) ∈ Complex.slitPlane) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ r-x = (t : ℂ)*(a-x) := by
  let z := 1-(x-a)/(r-a)
  change z ∉ Complex.slitPlane at h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at h
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h.2])
  let t : ℝ := -z.re/(1-z.re)
  have hd : 0 < 1-z.re := by linarith [h.1]
  refine ⟨t,div_nonneg (neg_nonneg.mpr h.1) hd.le,(div_lt_one hd).mpr (by linarith),?_⟩
  have he : (1-z)*(r-a) = x-a := by
    dsimp [z]
    rw [sub_sub_cancel, div_mul_cancel₀ _ (sub_ne_zero.mpr har.symm)]
  have h₀ : 1-z ≠ 0 := by rw [hz, ← Complex.ofReal_one, ← Complex.ofReal_sub]; exact_mod_cast hd.ne'
  have ht : (t : ℂ) = -z/(1-z) := by dsimp only [t]; push_cast; rw [← hz]
  rw [ht]
  field_simp [h₀]
  linear_combination he

private theorem complex_affine_pole_cut {a b r x : ℂ} (hab : a ≠ b) (har : a ≠ r)
    (h : (r-a)/(r-x) ∈ Complex.slitPlane) :
    1-(cubicLegendreCoordinate a b r)⁻¹*cubicLegendreCoordinate a b x ∈ Complex.slitPlane := by
  have he : 1-(cubicLegendreCoordinate a b r)⁻¹*cubicLegendreCoordinate a b x = ((r-a)/(r-x))⁻¹ := by
    dsimp [cubicLegendreCoordinate]
    rw [inv_div,inv_div]
    field_simp [sub_ne_zero.mpr har.symm,sub_ne_zero.mpr hab.symm]
    ring
  rw [he]
  exact OSR.Toolkit.inv_mem_slitPlane h

/-- If any branch is compatible with every required nonbranch pole, an
ordering of the three branches passes both algebraic slit tests as well.
Take the nearest compatible branch. If an algebraic test failed, the
obstructing branch would be closer on the segment toward the evaluation
point, where every pole test remains valid. -/
theorem complex_split_cubic_joint_affine_chart_exists {a b c x : ℂ} (P : Set ℂ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hP : ∀ r ∈ P, r ≠ x)
    (hgood : ∃ A ∈ ({a,b,c} : Set ℂ), ∀ r ∈ P, (r-A)/(r-x) ∈ Complex.slitPlane) :
    ∃ A B C : ℂ, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ (∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) ∧
      cubicLegendreCoordinate A B x ≠ 0 ∧
      1-cubicLegendreCoordinate A B x ∈ Complex.slitPlane ∧
      1-((B-A)/(C-A))*cubicLegendreCoordinate A B x ∈ Complex.slitPlane ∧
      ∀ r ∈ P, A ≠ r → 1-(cubicLegendreCoordinate A B r)⁻¹*cubicLegendreCoordinate A B x ∈ Complex.slitPlane := by
  let S : Set ℂ := {a,b,c}
  let G := {A ∈ S | ∀ r ∈ P, (r-A)/(r-x) ∈ Complex.slitPlane}
  have hfin : G.Finite := (((Set.finite_singleton c).insert b).insert a).subset fun _ h => h.1
  obtain ⟨A,⟨hAS,hAG⟩,hmin⟩ := Set.exists_min_image G (fun z => ‖x-z‖) hfin hgood
  have htest (B : ℂ) (hB : B ∈ S) (hAB : A ≠ B) : 1-(x-A)/(B-A) ∈ Complex.slitPlane := by
    by_contra hcut
    obtain ⟨t,ht,ht₁,he⟩ := complex_affine_cut_segment hAB hcut
    have hBG : B ∈ G := by
      refine ⟨hB,fun r hr => ?_⟩
      have hc₀ := Complex.starConvex_one_slitPlane (hAG r hr) (sub_nonneg.mpr ht₁.le) ht
        (show 1-t+t=1 by ring)
      convert hc₀ using 1
      rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, mul_one]
      field_simp [sub_ne_zero.mpr (hP r hr)]
      linear_combination -he
    have hxA : x ≠ A := by
      rcases (show A = a ∨ A = b ∨ A = c from by simpa [S] using hAS) with h | h | h
      · simpa [h] using hxa
      · simpa [h] using hxb
      · simpa [h] using hxc
    have hnorm : ‖x-B‖ = t*‖x-A‖ := by
      rw [norm_sub_rev x B,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht,norm_sub_rev A x]
    have hl := hmin B hBG
    rw [hnorm] at hl
    exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hxA) ht₁)
  have finish (B C : ℂ) (hB : B ∈ S) (hC : C ∈ S) (hxA : x ≠ A)
      (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
      (he : ∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) :
      ∃ A B C : ℂ, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ (∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) ∧
        cubicLegendreCoordinate A B x ≠ 0 ∧ 1-cubicLegendreCoordinate A B x ∈ Complex.slitPlane ∧
        1-((B-A)/(C-A))*cubicLegendreCoordinate A B x ∈ Complex.slitPlane ∧
        ∀ r ∈ P, A ≠ r → 1-(cubicLegendreCoordinate A B r)⁻¹*cubicLegendreCoordinate A B x ∈ Complex.slitPlane := by
    refine ⟨A,B,C,hAB,hAC,hBC,he,div_ne_zero (sub_ne_zero.mpr hxA) (sub_ne_zero.mpr hAB.symm),
      htest B hB hAB, ?_,fun r hr har => complex_affine_pole_cut hAB har (hAG r hr)⟩
    have he : ((B-A)/(C-A))*cubicLegendreCoordinate A B x = (x-A)/(C-A) := by
      dsimp [cubicLegendreCoordinate]
      field_simp [sub_ne_zero.mpr hAB.symm]
    rw [he]
    exact htest C hC hAC
  rcases (show A = a ∨ A = b ∨ A = c from by simpa [S] using hAS) with h | h | h
  · subst A; exact finish b c (by simp [S]) (by simp [S]) hxa hab hac hbc (fun _ => rfl)
  · subst A; exact finish a c (by simp [S]) (by simp [S]) hxb hab.symm hbc hac (fun _ => by ring)
  · subst A; exact finish a b (by simp [S]) (by simp [S]) hxc hac.symm hbc.symm hab (fun _ => by ring)

/-- Hermite reduction and the Legendre terminal when the genuine
nonbranch poles admit a common affine zero. Branch poles, regardless
of order, need no compatibility hypothesis. -/
theorem complex_split_cubic_joint_affine_primitive {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    {a b c q x : ℂ} {Y : ℂ → ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : q ≠ 0) (hY : Y x ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)))
    (hρ : Set.InjOn ρ ↑s) (hx : ∀ i ∈ s, x ≠ ρ i) (n : ι → ℕ) (N : Polynomial ℂ)
    (hgood : ∃ A ∈ ({a,b,c} : Set ℂ), ∀ i ∈ s, ρ i ≠ a → ρ i ≠ b → ρ i ≠ c →
      (ρ i-A)/(ρ i-x) ∈ Complex.slitPlane) :
    ∃ A B C : ℂ, (∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ) (R : ι → ℂ), RationalGerm (cubicLegendreCoordinate A B x) D ∧
        HasDerivAt (complexSplitCubicPrimitive s ρ R A B C q x Y D F E)
          (N.eval x / (∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  have hPval : q*((x-a)*(x-b)*(x-c)) ≠ 0 := by
    have hv : Y x^2 = q*((x-a)*(x-b)*(x-c)) := hs.self_of_nhds
    rw [← hv]
    exact pow_ne_zero 2 hY
  have hxa := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hPval)))
  have hxb := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hPval)))
  have hxc := sub_ne_zero.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hPval))
  let P : Set ℂ := {r | ∃ i ∈ s, r = ρ i ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c}
  have hp : ∀ r ∈ P, r ≠ x := by rintro _ ⟨i,hi,rfl,_⟩; exact (hx i hi).symm
  obtain ⟨A₀,hA₀,hcut⟩ := hgood
  have hgood' : ∃ A ∈ ({a,b,c} : Set ℂ), ∀ r ∈ P, (r-A)/(r-x) ∈ Complex.slitPlane := by
    refine ⟨A₀,hA₀,?_⟩
    rintro _ ⟨i,hi,rfl,ha,hb,hc⟩
    exact hcut i hi ha hb hc
  obtain ⟨A,B,C,hAB,hAC,hBC,he,h0,h1,hk,hcuts⟩ :=
    complex_split_cubic_joint_affine_chart_exists P hab hac hbc hxa hxb hxc hp hgood'
  have hs' := hs.mono fun t ht => by simpa only [he] using ht
  let V := cubicLegendreCoordinate A B
  let k := (B-A)/(C-A)
  have hPi (i : ι) (hi : i ∈ s) (hn : V (ρ i)*(1-V (ρ i))*(1-k*V (ρ i)) ≠ 0) :
      1-(V (ρ i))⁻¹*V x ∈ Complex.slitPlane := by
    have hd := sub_ne_zero.mpr hAB.symm
    have hc := sub_ne_zero.mpr hAC.symm
    have hA : ρ i ≠ A := by rintro h; apply hn; rw [h]; simp [V,cubicLegendreCoordinate]
    have hB : ρ i ≠ B := by rintro h; apply hn; rw [h]; simp [V,cubicLegendreCoordinate,hd]
    have hC : ρ i ≠ C := by
      rintro h
      have hkC : k*V C = 1 := by
        dsimp [k,V,cubicLegendreCoordinate]
        field_simp [hd,hc]
      exact hn (by rw [h,hkC,sub_self,mul_zero])
    have hroot : (ρ i-a)*(ρ i-b)*(ρ i-c) ≠ 0 := by
      rw [he]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hA) (sub_ne_zero.mpr hB)) (sub_ne_zero.mpr hC)
    exact hcuts (ρ i) ⟨i,hi,rfl, fun h => hroot (by simp [h]), fun h => hroot (by simp [h]),
      fun h => hroot (by simp [h])⟩ hA.symm
  obtain ⟨D,F,E,R,hD,_,hderiv⟩ := complex_split_cubic_hermite_primitive_with_residues
    hAB hAC hBC hq hy hs' hρ hx n N h0 h1 hk hPi
  exact ⟨A,B,C,he,D,F,E,R,hD,hderiv⟩

/-- Affine permutations suffice when every denominator pole is at a
branch point. Arbitrary branch-pole orders are reduced before the
elliptic terminal, so no third-kind slit hypothesis is needed. -/
theorem complex_branch_poles_split_cubic_primitive {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    {a b c q x : ℂ} {Y : ℂ → ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : q ≠ 0) (hY : Y x ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)))
    (hρ : Set.InjOn ρ ↑s) (hbranch : ∀ i ∈ s, ρ i = a ∨ ρ i = b ∨ ρ i = c)
    (n : ι → ℕ) (N : Polynomial ℂ) :
    ∃ A B C : ℂ, (∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ), RationalGerm (cubicLegendreCoordinate A B x) D ∧
        HasDerivAt (complexSplitCubicPrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0)
          A B C q x Y D F E)
          (N.eval x / (∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  have hP : q*((x-a)*(x-b)*(x-c)) ≠ 0 := by
    have hval : Y x^2 = q*((x-a)*(x-b)*(x-c)) := hs.self_of_nhds
    rw [← hval]
    exact pow_ne_zero 2 hY
  have hxa := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hP)))
  have hxb := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hP)))
  have hxc := sub_ne_zero.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hP))
  have hreg (i : ι) (hi : i ∈ s) : x ≠ ρ i := by
    rcases hbranch i hi with h | h | h <;> rw [h] <;> assumption
  obtain ⟨A,B,C,hAB,hAC,hBC,he,h0,h1,hk⟩ :=
    complex_split_cubic_affine_chart_exists hab hac hbc hxa hxb hxc
  have hs' := hs.mono fun t ht => by simpa only [he] using ht
  let U := cubicLegendreCoordinate A B
  let k := (B-A)/(C-A)
  have hzero (i : ι) (hi : i ∈ s) : U (ρ i)*(1-U (ρ i))*(1-k*U (ρ i)) = 0 := by
    have hP₀ : (ρ i-a)*(ρ i-b)*(ρ i-c) = 0 := by
      rcases hbranch i hi with hh | hh | hh <;> simp [hh]
    rw [he,mul_eq_zero,mul_eq_zero,or_assoc] at hP₀
    have hAB' := sub_ne_zero.mpr hAB.symm
    have hAC' := sub_ne_zero.mpr hAC.symm
    rcases hP₀ with hP₀ | hP₀ | hP₀
    · rw [sub_eq_zero.mp hP₀]
      have hU : U A = 0 := by simp [U,cubicLegendreCoordinate]
      rw [hU,zero_mul,zero_mul]
    · rw [sub_eq_zero.mp hP₀]
      have hU : U B = 1 := div_self hAB'
      rw [hU,sub_self,mul_zero,zero_mul]
    · rw [sub_eq_zero.mp hP₀]
      have hU : k*U C = 1 := by
        change (B-A)/(C-A)*((C-A)/(B-A)) = 1
        field_simp
      rw [hU,sub_self,mul_zero]
  obtain ⟨D,F,E,R,hD,hR,hF⟩ := complex_split_cubic_hermite_primitive_with_residues
    hAB hAC hBC hq hy hs' hρ hreg n N h0 h1 hk (fun i hi h => (h (hzero i hi)).elim)
  have hR₀ (i : ι) (hi : i ∈ s) : R i = 0 := by
    by_contra h
    exact hR i hi h (hzero i hi)
  rw [complex_split_cubic_primitive_eq_empty hR₀] at hF
  exact ⟨A,B,C,he,D,F,E,hD,hF⟩

/-- In particular, a polynomial coefficient requires only F and E. -/
theorem complex_polynomial_split_cubic_primitive {a b c q x : ℂ} {Y : ℂ → ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : q ≠ 0) (hY : Y x ≠ 0)
    (hy : DifferentiableAt ℂ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c))) (N : Polynomial ℂ) :
    ∃ A B C : ℂ, (∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ), RationalGerm (cubicLegendreCoordinate A B x) D ∧
        HasDerivAt (complexSplitCubicPrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0)
          A B C q x Y D F E) (N.eval x/Y x) x := by
  simpa using complex_branch_poles_split_cubic_primitive
    (s := (∅ : Finset Unit)) (ρ := fun _ => 0) hab hac hbc hq hY hy hs (by simp) (by simp) (fun _ => 0) N

/-- With evaluation at zero and a simple pole at one, a real zero branch
beyond one fails the third-kind slit test. Thus if all three roots are
real and greater than one, no affine permutation gives a joint chart. -/
theorem complex_affine_pole_cut_failure {a : ℝ} (ha : 1 < a) :
    ¬ (1-((0 : ℂ)-(a : ℂ))/(1-(a : ℂ))) ∈ Complex.slitPlane := by
  norm_cast
  rw [Complex.ofReal_mem_slitPlane]
  have h : (1 : ℝ)-(0-a)/(1-a) = 1/(1-a) := by
    field_simp [show 1-a ≠ 0 by linarith]
    ring
  rw [h]
  exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))

end OSR.RubiExtension.Toolkit
