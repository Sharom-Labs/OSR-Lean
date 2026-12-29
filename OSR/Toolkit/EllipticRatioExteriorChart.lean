module

public import OSR.Toolkit.EllipticRatio

@[expose] public section
noncomputable section

/-! The real chart for the ratio of two affine trigonometric radicands on `|k|>1`.
The radical signs determine the ray, while the affine inequalities determine whether it is reached. -/

namespace OSR.Toolkit
open OSR OSR.Heads Filter Topology

/-- The simultaneous strict positivity of two affine functions on the positive ray.
The sign of `P` fixes the ordering of their roots through the determinant. -/
theorem exists_pos_affine_pair_iff {P Q B D : ℝ} (hΔ : (B*Q-D*P)*P < 0) :
    (∃ y : ℝ, 0 < y ∧ 0 < P+B*y ∧ 0 < Q+D*y) ↔
      (0 < P ∧ (0 < Q ∨ 0 < D)) ∨ (P < 0 ∧ 0 < B) := by
  have hp0 : P ≠ 0 := right_ne_zero_of_mul hΔ.ne
  constructor
  · rintro ⟨y,hy,hu,hv⟩
    rcases lt_or_gt_of_ne hp0 with hp | hp
    · exact .inr ⟨hp, pos_of_mul_pos_left (by linarith) hy.le⟩
    · left
      refine ⟨hp, or_iff_not_imp_left.2 fun hn => ?_⟩
      exact pos_of_mul_pos_left (by linarith [le_of_not_gt hn]) hy.le
  · rintro (⟨hp,hq | hd⟩ | ⟨hp,hb⟩)
    · have hp' : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < P + B*y :=
        ((show ContinuousAt (fun y : ℝ => P+B*y) 0 by fun_prop).eventually
          (lt_mem_nhds (by simpa using hp))).filter_mono nhdsWithin_le_nhds
      have hq' : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < Q + D*y :=
        ((show ContinuousAt (fun y : ℝ => Q+D*y) 0 by fun_prop).eventually
          (lt_mem_nhds (by simpa using hq))).filter_mono nhdsWithin_le_nhds
      exact ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and (hp'.and hq')).exists
    · by_cases hq : 0 < Q
      · have hu : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < P+B*y ∧ 0 < Q+D*y :=
          (((show ContinuousAt (fun y : ℝ => P+B*y) 0 by fun_prop).eventually
            (lt_mem_nhds (by simpa using hp))).and ((show ContinuousAt (fun y : ℝ => Q+D*y) 0 by fun_prop).eventually
            (lt_mem_nhds (by simpa using hq)))).filter_mono nhdsWithin_le_nhds
        exact ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and hu).exists
      · let z := -Q/D
        have hz : 0 ≤ z := div_nonneg (by linarith [le_of_not_gt hq]) hd.le
        have hΔ' := (mul_neg_iff.1 hΔ).resolve_left (fun h => hp.not_gt h.2)
        have hu0 : P+B*z = (D*P-B*Q)/D := by dsimp [z]; field_simp; ring
        have huz : 0 < P+B*z := hu0 ▸ div_pos (by linarith [hΔ'.1]) hd
        obtain ⟨y,hy,huy⟩ := ((show ∀ᶠ y : ℝ in 𝓝[>] z, z < y from self_mem_nhdsWithin).and
          (((show ContinuousAt (fun y : ℝ => P+B*y) z by fun_prop).eventually (lt_mem_nhds huz)).filter_mono
            nhdsWithin_le_nhds)).exists
        have he : Q+D*z = 0 := by dsimp [z]; field_simp; ring
        exact ⟨y, hz.trans_lt hy, huy, by linarith [mul_lt_mul_of_pos_left hy hd]⟩
    · let z := -P/B
      have hz : 0 < z := div_pos (by linarith) hb
      have hΔ' := (mul_neg_iff.1 hΔ).resolve_right (fun h => hp.not_gt h.2)
      have hv0 : Q+D*z = (B*Q-D*P)/B := by dsimp [z]; field_simp; ring
      have hvz : 0 < Q+D*z := hv0 ▸ div_pos hΔ'.1 hb
      obtain ⟨y,hy,hvy⟩ := ((show ∀ᶠ y : ℝ in 𝓝[>] z, z < y from self_mem_nhdsWithin).and
        (((show ContinuousAt (fun y : ℝ => Q+D*y) z by fun_prop).eventually (lt_mem_nhds hvz)).filter_mono
          nhdsWithin_le_nhds)).exists
      have he : P+B*z = 0 := by dsimp [z]; field_simp; ring
      exact ⟨y, hz.trans hy, by linarith [mul_lt_mul_of_pos_left hy hb], hvy⟩

/-- Exactly the parameter charts meeting the written radicals on either exterior ray. -/
def ExteriorRatioChart (a b c d : ℝ) : Prop :=
  let Δ := b*c - a*d
  0 < (c+d)*(a+b) ∧ 0 < (a+b)*(a-b) ∧
    ((Δ*(a+b) < 0 ∧ (0 < a+b ∨ a+b < 0 ∧ 0 < b)) ∨
     (0 < Δ*(a+b) ∧ ((0 < a-b ∧ (0 < c-d ∨ d < 0)) ∨ a-b < 0 ∧ b < 0)))

private theorem inv_mul_pos_iff {u v : ℝ} : 0 < u*v⁻¹ ↔ 0 < u*v := by
  rw [mul_pos_iff, mul_pos_iff, inv_pos, inv_lt_zero]

private theorem exterior_ratio_at {a b c d k : ℝ} (hq : 0 < c+d*k) :
    RatioIsAdmissible a b c d k ↔
      0 < (c+d)*(a+b) ∧ 0 < a+b*k ∧
        ((b*c-a*d)*(a+b)*(1-k) > 0 ∧ -((b*c-a*d)*(a-b))*(1+k) > 0) := by
  constructor
  · intro h
    refine ⟨inv_mul_pos_iff.1 h.rho, h.P, ?_⟩
    have h₁ := h.r1
    have h₂ := h.r2
    change 0 < (b*c-a*d)*(1-k)*((c+d*k)⁻¹*(a+b)⁻¹) at h₁
    change 0 < -((b*c-a*d)*(1+k)*((c+d*k)⁻¹*(a-b)⁻¹)) at h₂
    rw [show (b*c-a*d)*(1-k)*((c+d*k)⁻¹*(a+b)⁻¹) =
      ((b*c-a*d)*(1-k)*(a+b)⁻¹)*(c+d*k)⁻¹ by ring] at h₁
    rw [show -((b*c-a*d)*(1+k)*((c+d*k)⁻¹*(a-b)⁻¹)) =
      (-(b*c-a*d)*(1+k)*(a-b)⁻¹)*(c+d*k)⁻¹ by ring] at h₂
    have h1 := inv_mul_pos_iff.1 (pos_of_mul_pos_left h₁ (inv_pos.2 hq).le)
    have h2 := inv_mul_pos_iff.1 (pos_of_mul_pos_left h₂ (inv_pos.2 hq).le)
    exact ⟨by convert h1 using 1; ring, by convert h2 using 1; ring⟩
  · rintro ⟨hρ,hp,h₁,h₂⟩
    have h1 : 0 < ((b*c-a*d)*(1-k)*(a+b)⁻¹)*(c+d*k)⁻¹ := by
      apply mul_pos (inv_mul_pos_iff.2 ?_) (inv_pos.2 hq)
      convert h₁ using 1; ring
    have h2 : 0 < (-(b*c-a*d)*(1+k)*(a-b)⁻¹)*(c+d*k)⁻¹ := by
      apply mul_pos (inv_mul_pos_iff.2 ?_) (inv_pos.2 hq)
      convert h₂ using 1; ring
    refine ⟨inv_mul_pos_iff.2 hρ,hp,hq,?_,?_⟩
    · convert h1 using 1; ring
    · convert h2 using 1; ring

/-- The two radicals and the two source bases admit an exterior coordinate precisely on this parameter chart. -/
theorem exteriorRatioChart_iff (a b c d : ℝ) :
    ExteriorRatioChart a b c d ↔ ∃ k : ℝ, (1 < k ∨ k < -1) ∧ RatioIsAdmissible a b c d k := by
  let Δ := b*c-a*d
  constructor
  · rintro ⟨hρ,hPM,hplus | hminus⟩
    · have hsign : Δ*(a+b) < 0 := hplus.1
      have hminusSign : Δ*(a-b) < 0 := by
        rcases mul_pos_iff.1 hPM with hp | hp
        · exact mul_neg_of_neg_of_pos ((mul_neg_iff.1 hsign).resolve_left (fun h => hp.1.not_gt h.2)).1 hp.2
        · exact mul_neg_of_pos_of_neg ((mul_neg_iff.1 hsign).resolve_right (fun h => hp.1.not_gt h.2)).1 hp.2
      have hc : 0 < a+b ∧ (0 < c+d ∨ 0 < d) ∨ a+b < 0 ∧ 0 < b := hplus.2.imp
        (fun hP => ⟨hP, .inl (pos_of_mul_pos_left hρ hP.le)⟩) id
      obtain ⟨y,hy,hp,hq⟩ := (exists_pos_affine_pair_iff (P := a+b) (Q := c+d) (B := b) (D := d)
        (by convert hsign using 1 ; dsimp [Δ]; ring)).2 hc
      have hk : 1 < 1+y := by linarith
      have hq' : 0 < c+d*(1+y) := by linarith
      refine ⟨1+y,.inl hk,(exterior_ratio_at hq').2 ⟨hρ,by linarith, ?_, ?_⟩⟩
      · exact mul_pos_of_neg_of_neg hsign (by linarith)
      · exact mul_pos (neg_pos.2 hminusSign) (by linarith)
    · have hsign : 0 < Δ*(a+b) := hminus.1
      have hminusSign : 0 < Δ*(a-b) := by
        rcases mul_pos_iff.1 hPM with hp | hp
        · exact mul_pos (pos_of_mul_pos_left hsign hp.1.le) hp.2
        · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hsign hp.1.le) hp.2
      have hc : 0 < a-b ∧ (0 < c-d ∨ 0 < -d) ∨ a-b < 0 ∧ 0 < -b := by
        simpa only [neg_pos] using hminus.2
      obtain ⟨y,hy,hp,hq⟩ := (exists_pos_affine_pair_iff (P := a-b) (Q := c-d) (B := -b) (D := -d)
        (show ((-b)*(c-d)-(-d)*(a-b))*(a-b) < 0 by
          convert neg_lt_zero.2 hminusSign using 1 ; dsimp [Δ]; ring)).2 hc
      have hk : -(1+y) < -1 := by linarith
      have hq' : 0 < c+d*(-(1+y)) := by linarith
      refine ⟨-(1+y),.inr hk,(exterior_ratio_at hq').2 ⟨hρ,by linarith, ?_, ?_⟩⟩
      · exact mul_pos hsign (by linarith)
      · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hminusSign) (by linarith)
  · rintro ⟨k,hk,h⟩
    obtain ⟨hρ,hp,h₁,h₂⟩ := (exterior_ratio_at h.Q).1 h
    refine ⟨hρ,?_,?_⟩
    · have hpq : 0 < (Δ*(a+b))*(Δ*(a-b)) := by
        rcases hk with hk | hk
        · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left h₁ (by linarith))
            (neg_pos.1 (pos_of_mul_pos_left h₂ (by linarith)))
        · exact mul_pos (pos_of_mul_pos_left h₁ (by linarith))
            (neg_neg_iff_pos.1 (neg_of_mul_pos_left h₂ (by linarith)))
      have he : (Δ*(a+b))*(Δ*(a-b)) = Δ^2*((a+b)*(a-b)) := by ring
      rw [he] at hpq
      exact pos_of_mul_pos_right hpq (sq_nonneg _)
    · rcases hk with hk | hk
      · have hsign : Δ*(a+b) < 0 := neg_of_mul_pos_left h₁ (by linarith)
        have hc := (exists_pos_affine_pair_iff (P := a+b) (Q := c+d) (B := b) (D := d)
          (by convert hsign using 1 ; dsimp [Δ]; ring)).1 ⟨k-1,by linarith,by linarith,by linarith [h.Q]⟩
        exact .inl ⟨hsign,hc.imp And.left id⟩
      · have hsign : 0 < Δ*(a+b) := pos_of_mul_pos_left h₁ (by linarith)
        have hs' : 0 < Δ*(a-b) := neg_neg_iff_pos.1 (neg_of_mul_pos_left h₂ (by linarith))
        have hc := (exists_pos_affine_pair_iff (P := a-b) (Q := c-d) (B := -b) (D := -d)
          (show ((-b)*(c-d)-(-d)*(a-b))*(a-b) < 0 by
            convert neg_lt_zero.2 hs' using 1 ; dsimp [Δ]; ring)).1 ⟨-k-1,by linarith,by linarith,by linarith [h.Q]⟩
        exact .inr ⟨hsign,by simpa only [neg_pos] using hc⟩

/-- Admissibility persists on a neighborhood of a continuous coordinate. -/
theorem RatioIsAdmissible.eventually_of_continuousAt {a b c d t : ℝ} {k : ℝ → ℝ}
    (h : RatioIsAdmissible a b c d (k t)) (hk : ContinuousAt k t) :
    ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (k v) := by
  have hU : ContinuousAt (fun v => a+b*k v) t := (hk.const_mul b).const_add a
  have hV : ContinuousAt (fun v => c+d*k v) t := (hk.const_mul d).const_add c
  have hr1 : ContinuousAt (fun v => firstEllipticRadicandValue a b c d (k v)) t := by
    unfold firstEllipticRadicandValue
    exact ((hk.neg.const_add 1).const_mul _).fun_mul ((hV.fun_inv₀ h.Q.ne').mul_const _)
  have hr2 : ContinuousAt (fun v => secondEllipticRadicandValue a b c d (k v)) t := by
    unfold secondEllipticRadicandValue
    exact (((hk.const_add 1).const_mul _).fun_mul ((hV.fun_inv₀ h.Q.ne').mul_const _)).neg
  filter_upwards [hU.eventually (lt_mem_nhds h.P), hV.eventually (lt_mem_nhds h.Q),
    hr1.eventually (lt_mem_nhds h.r1), hr2.eventually (lt_mem_nhds h.r2)] with v hP hQ h1 h2
  exact ⟨h.rho,hP,hQ,h1,h2⟩

/-- The inverse sine or cosine reaches any strict exterior cosecant or secant value. -/
theorem exteriorRatioChart_near_trig {a b c d e f : ℝ} (h : ExteriorRatioChart a b c d) (hf : f ≠ 0) (sec : Bool) :
    ∃ t, ∀ᶠ v in 𝓝 t, Real.sin (e+f*v) ≠ 0 ∧ Real.cos (e+f*v) ≠ 0 ∧
      RatioIsAdmissible a b c d (if sec then RealFunctions.sec (e+f*v) else RealFunctions.csc (e+f*v)) := by
  obtain ⟨k,hk,hR⟩ := (exteriorRatioChart_iff a b c d).1 h
  have hk' : 1 < |k| := by rcases hk with hk | hk
                           · rw [abs_of_pos (by linarith)]; exact hk
                           · rw [abs_of_neg (by linarith)]; linarith
  have hk0 : k ≠ 0 := fun hz => by rw [hz,abs_zero] at hk'; linarith
  have hki : |k⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hk'
  have ⟨hk₁,hk₂⟩ := abs_lt.1 hki
  let θ := if sec then Real.arccos k⁻¹ else Real.arcsin k⁻¹
  let t := (θ-e)/f
  have ht : e+f*t = θ := by dsimp [t]; field_simp; ring
  have hc : ContinuousAt (fun v : ℝ => Real.cos (e+f*v)) t := by fun_prop
  have hs : ContinuousAt (fun v : ℝ => Real.sin (e+f*v)) t := by fun_prop
  cases sec
  · have he : Real.sin (e+f*t) = k⁻¹ := by rw [ht]; exact Real.sin_arcsin hk₁.le hk₂.le
    have hs0 : Real.sin (e+f*t) ≠ 0 := he ▸ inv_ne_zero hk0
    have hc0 : Real.cos (e+f*t) ≠ 0 := by
      intro h0
      have hh := Real.sin_sq_add_cos_sq (e+f*t)
      rw [he,h0] at hh
      nlinarith [mul_pos (by linarith : 0 < 1-k⁻¹) (by linarith : 0 < 1+k⁻¹)]
    have hkC : ContinuousAt (fun v => RealFunctions.csc (e+f*v)) t := by
      simpa [RealFunctions.csc,one_div] using hs.fun_inv₀ hs0
    have hh : RatioIsAdmissible a b c d (RealFunctions.csc (e+f*t)) := by simpa [RealFunctions.csc,he] using hR
    exact ⟨t, (hs.eventually_ne hs0).and ((hc.eventually_ne hc0).and (RatioIsAdmissible.eventually_of_continuousAt (t := t) hh hkC))⟩
  · have he : Real.cos (e+f*t) = k⁻¹ := by rw [ht]; exact Real.cos_arccos hk₁.le hk₂.le
    have hc0 : Real.cos (e+f*t) ≠ 0 := he ▸ inv_ne_zero hk0
    have hs0 : Real.sin (e+f*t) ≠ 0 := by
      intro h0
      have hh := Real.sin_sq_add_cos_sq (e+f*t)
      rw [he,h0] at hh
      nlinarith [mul_pos (by linarith : 0 < 1-k⁻¹) (by linarith : 0 < 1+k⁻¹)]
    have hkC : ContinuousAt (fun v => RealFunctions.sec (e+f*v)) t := by
      simpa [RealFunctions.sec,one_div] using hc.fun_inv₀ hc0
    have hh : RatioIsAdmissible a b c d (RealFunctions.sec (e+f*t)) := by simpa [RealFunctions.sec,he] using hR
    exact ⟨t, (hs.eventually_ne hs0).and ((hc.eventually_ne hc0).and (RatioIsAdmissible.eventually_of_continuousAt (t := t) hh hkC))⟩

theorem exteriorRatioChart_of_conditions {a b c d : ℝ}
    (h : 0 < (c+d)*(a+b) ∧ 0 < (a+b)*(a-b) ∧ (b*c-a*d)*(a+b) ≠ 0 ∧
      (0 < (b*c-a*d)*(a+b) ∨ 0 < a+b ∨ 0 < b) ∧
      ((b*c-a*d)*(a+b) < 0 ∨ a-b < 0 ∨ 0 < c-d ∨ d < 0) ∧
      ((b*c-a*d)*(a+b) < 0 ∨ 0 < a-b ∨ b < 0)) : ExteriorRatioChart a b c d := by
  obtain ⟨h1,h2,h0,hp,hm1,hm2⟩ := h
  refine ⟨h1,h2,?_⟩
  rcases mul_pos_iff.1 h2 with hs | hs <;> rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact .inl ⟨hneg,.inl hs.1⟩
  · exact .inr ⟨hpos,.inl ⟨hs.2, (hm1.resolve_left hpos.not_gt).resolve_left hs.2.not_gt⟩⟩
  · exact .inl ⟨hneg, .inr ⟨hs.1,(hp.resolve_left hneg.not_gt).resolve_left hs.1.not_gt⟩⟩
  · exact .inr ⟨hpos, .inr ⟨hs.2,(hm2.resolve_left hpos.not_gt).resolve_left hs.2.not_gt⟩⟩

open Expr in
/-- The varying radicands and cosine divisor for the ratio with numerator `a + b csc θ`. -/
def cosecantPiRatioCuts (θ a b c d : Expr) : List Expr :=
  let k := app1 .csc θ
  let P := app2 .add a (app2 .mul b k)
  let Q := app2 .add c (app2 .mul d k)
  let Δ := app2 .add (app2 .mul b c) (app2 .mul (app2 .mul (.int (-1)) a) d)
  let r₁ := app2 .mul (app2 .mul Δ (app2 .add (.int 1) (app2 .mul (.int (-1)) k)))
    (pow (app2 .mul (app2 .add a b) Q) (.int (-1)))
  let r₂ := app2 .mul (app2 .mul (app2 .mul (.int (-1)) Δ) (app2 .add (.int 1) k))
    (pow (app2 .mul (app2 .add a (app2 .mul (.int (-1)) b)) Q) (.int (-1)))
  [P, Q, r₁, r₂, pow (app1 .cos θ) (.int 2)]

/-- On the written ratio chart the only additional third-kind restriction is a nonzero endpoint pole factor. -/
theorem RatioIsAdmissible.realEllipticPiDomain_of_ne {a b c d k n : ℝ}
    (h : RatioIsAdmissible a b c d k) (hn : 1 - n * sineOfEllipticAmplitude a b c d k ^ 2 ≠ 0) :
    RealEllipticPiDomain n (Real.arcsin (sineOfEllipticAmplitude a b c d k)) (ellipticParameterOfRatio a b c d) :=
  ⟨h.dom, by rw [h.sin_arcsin_sineOfEllipticAmplitude_sq]; exact hn, fun _ => h.abs_lt⟩

end OSR.Toolkit
