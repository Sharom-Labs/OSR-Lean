module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # The centered primitive for a linear weight times a nested root

Write the linear weight as a constant times `z`, where `z` is the translated
variable. The two coefficient guards say that the inner root multiplied by
its coefficient, `V`, satisfies `V² = (A + E z)² + (B - E²) z²`.
The regular expression below cancels the printed pole at `z = 0` whenever
the outer root is nonzero. It does not divide by `B - E²`. -/

namespace OSR.Toolkit

open Filter Topology

def centeredW {𝕜 : Type*} [Field 𝕜] (A E B z : 𝕜) : 𝕜 :=
  3 * B ^ 2 * z ^ 2 + A * B * E * z + 2 * A ^ 2 * (B - 2 * E ^ 2)

def centeredY {𝕜 : Type*} [Field 𝕜] (A E B z : 𝕜) : 𝕜 :=
  (B - E ^ 2) * A * z * (B * z - 4 * A * E)

private theorem centered_identity {𝕜 : Type*} [Field 𝕜] {A E B z V U : 𝕜}
    (hv : V ^ 2 = A ^ 2 + 2 * A * E * z + B * z ^ 2) (hu : U = A + E * z + V) :
    let W := centeredW A E B z
    let Y := centeredY A E B z
    let W' := 6 * B ^ 2 * z + A * B * E
    let Y' := (B - E ^ 2) * A * (2 * B * z - 4 * A * E)
    (E * V + A * E + B * z) * (U * W - Y) + 2 * V * (U ^ 2 * W' + U * Y') =
      15 * B ^ 2 * z * V * U ^ 2 := by
  dsimp only [centeredW, centeredY]
  linear_combination ( (E * V + A * E + B * z) * (3 * B ^ 2 * z ^ 2 + A * B * E * z + 2 * A ^ 2 * (B - 2 * E ^ 2)) +
    V * (U + (A + E * z + V)) * (2 * A * B * E - 3 * B ^ 2 * z) +
    2 * V * ((B - E ^ 2) * A * (2 * B * z - 4 * A * E))) * hu +
    (-2 * A ^ 2 * B * E + 4 * A ^ 2 * E ^ 3 - 2 * A * B ^ 2 * z + A * B * E ^ 2 * z +
      2 * A * B * E * V - 3 * B ^ 2 * E * z ^ 2 - 3 * B ^ 2 * V * z) * hv

/-- The centered formula on a neighborhood where the outer root is nonzero. -/
def linearWeightedNestedPrimitive {𝕜 : Type*} [Field 𝕜] (A E B z R : 𝕜) : 𝕜 :=
  (2 / (15 * B ^ 2)) * (R * (3 * B ^ 2 * z ^ 2 + A * B * E * z + 2 * A ^ 2 * (B - 2 * E ^ 2)) + centeredY A E B z / R)

theorem hasDerivAt_linearWeightedNestedPrimitive {𝕜 : Type*} [RCLike 𝕜]
    {A E B t V : 𝕜} {R : 𝕜 → 𝕜}
    (hB : B ≠ 0) (hV : V ≠ 0) (hR : R t ≠ 0)
    (hv : V ^ 2 = A ^ 2 + 2 * A * E * t + B * t ^ 2)
    (hr : R t ^ 2 = A + E * t + V)
    (hd : HasDerivAt R ((E + (A * E + B * t) / V) / (2 * R t)) t) :
    HasDerivAt (fun z => linearWeightedNestedPrimitive A E B z (R z)) (t * R t) t := by
  have hW : HasDerivAt (centeredW A E B) (6 * B ^ 2 * t + A * B * E) t := by
    unfold centeredW
    convert ((((hasDerivAt_id t).pow 2).const_mul (3 * B ^ 2)).add
      ((hasDerivAt_id t).const_mul (A * B * E))).add_const (2 * A ^ 2 * (B - 2 * E ^ 2)) using 1
    · funext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]; ring
  have hY : HasDerivAt (centeredY A E B) ((B - E ^ 2) * A * (2 * B * t - 4 * A * E)) t := by
    unfold centeredY
    convert (((hasDerivAt_id t).const_mul ((B - E ^ 2) * A)).mul
      (((hasDerivAt_id t).const_mul B).sub_const (4 * A * E))) using 1
    · funext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]; ring
  refine ((hd.mul hW).add (hY.div hd hR) |>.const_mul (2 / (15 * B ^ 2))).congr_deriv ?_
  have cert := centered_identity hv hr
  dsimp only at cert
  field_simp
  linear_combination cert


/-- In the perfect-square case the outer radicand is either zero or `2(A+E z)`.
This polynomial in its square root does not divide by that root. -/
def linearWeightedSquarePrimitive {𝕜 : Type*} [Field 𝕜] (A E R : 𝕜) : 𝕜 :=
  R ^ 3 * (3 * R ^ 2 - 10 * A) / (30 * E ^ 2)

theorem hasDerivAt_linearWeightedSquarePrimitive {𝕜 : Type*} [RCLike 𝕜]
    {A E t z : 𝕜} {R : 𝕜 → 𝕜} (hE : E ≠ 0) (hR : R t ≠ 0)
    (hr : R t ^ 2 = 2 * (A + E * z)) (hd : HasDerivAt R (E / R t) t) :
    HasDerivAt (fun x => linearWeightedSquarePrimitive A E (R x)) (z * R t) t := by
  have h₁ := (hd.fun_pow 2).const_mul (3 : 𝕜) |>.sub_const (10 * A)
  refine (((hd.fun_pow 3).fun_mul h₁).div_const (30 * E ^ 2)).congr_deriv ?_
  field_simp
  linear_combination 15 * R t ^ 2 * hr


/-- At a real transition the cubic power of the outer root still has derivative
zero, even though the root itself need not be differentiable. -/
theorem hasDerivAt_linearWeightedSquarePrimitive_real {A E t z : ℝ} {R : ℝ → ℝ}
    (hE : E ≠ 0) (hcont : ContinuousAt R t) (hR : ∀ x, 0 ≤ R x)
    (hbranch : ∀ᶠ x in 𝓝 t, R x = 0 ∨ R x ^ 2 = 2 * (A + E * (z + (x - t)))) :
    HasDerivAt (fun x => linearWeightedSquarePrimitive A E (R x)) (z * R t) t := by
  by_cases h0 : R t = 0
  · rw [h0, mul_zero]
    suffices H : HasDerivAt (fun x => R x ^ 3) 0 t by
      have h5 : HasDerivAt (fun x => R x ^ 3 * R x ^ 2) 0 t := by
        rw [hasDerivAt_iff_tendsto_slope] at H ⊢
        have hm := H.mul ((hcont.pow 2).tendsto.mono_left nhdsWithin_le_nhds)
        rw [zero_mul] at hm
        refine hm.congr' (.of_forall fun x => ?_)
        simp only [slope_def_field, h0, zero_pow (by decide : (3 : ℕ) ≠ 0),
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero, Pi.pow_apply]
        ring
      have hF := ((h5.const_mul (3 : ℝ)).sub (H.const_mul (10 * A))).div_const (30 * E ^ 2)
      simpa [linearWeightedSquarePrimitive, mul_sub, mul_assoc, mul_left_comm, mul_comm] using hF
    by_cases hL : A + E * z = 0
    · rw [hasDerivAt_iff_tendsto_slope]
      have hlim : Tendsto (fun x => |2 * E * R x|) (𝓝[≠] t) (𝓝 0) := by
        simpa [h0] using (((hcont.const_mul (2 * E)).abs).tendsto.mono_left nhdsWithin_le_nhds)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [nhdsWithin_le_nhds hbranch, self_mem_nhdsWithin] with x hx hxt
      have hh : x - t ≠ 0 := sub_ne_zero.mpr hxt
      rw [slope_def_field, h0, zero_pow (by decide : (3 : ℕ) ≠ 0), sub_zero, Real.norm_eq_abs]
      rcases hx with hx | hx
      · simp [hx]
      · have H : R x ^ 2 = (2 * E) * (x - t) := by linear_combination hx + 2 * hL
        rw [show R x ^ 3 / (x - t) = 2 * E * R x by
          rw [pow_succ, H]; field_simp]
    · have H : ∀ᶠ x in 𝓝 t, R x ^ 2 ≠ 2 * (A + E * (z + (x - t))) := by
        have hf : ContinuousAt (fun x => 2 * (A + E * (z + (x - t)))) t := by fun_prop
        simpa only [Pi.sub_apply, Pi.pow_apply, sub_ne_zero] using ((hcont.pow 2).sub hf).eventually_ne (y := 0) (by simp [h0, hL])
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ((hbranch.and H).mono fun _ h => by simp [h.1.resolve_right h.2])
  · have heq : ∀ᶠ x in 𝓝 t, R x = Real.sqrt (2 * (A + E * (z + (x - t)))) := by
      filter_upwards [hbranch, hcont.eventually_ne h0] with x hb hx
      rw [← hb.resolve_left hx, Real.sqrt_sq (hR x)]
    have hpos : 2 * (A + E * (z + (t - t))) ≠ 0 := by
      intro h
      apply h0
      exact heq.self_of_nhds.trans (by rw [h, Real.sqrt_zero])
    have hlin : HasDerivAt (fun x => 2 * (A + E * (z + (x - t)))) (2 * E) t := by
      convert (((((hasDerivAt_id' t).sub_const t).const_add z).const_mul E).const_add A).const_mul 2 using 1; simp
    have h := ((Real.hasDerivAt_sqrt hpos).comp t hlin).congr_of_eventuallyEq heq
    have hrd : HasDerivAt R (E / R t) t := by
      refine h.congr_deriv ?_
      rw [heq.self_of_nhds]
      field_simp
    apply hasDerivAt_linearWeightedSquarePrimitive hE h0 _ hrd
    simpa using hbranch.self_of_nhds.resolve_left h0

/-- Remove the opposing integration constants at the two sides of the real center. -/
noncomputable def linearWeightedRegularPrimitive (A E B z R K : ℝ) : ℝ :=
  let D := B - E ^ 2
  (2 / (15 * B ^ 2)) * (R * (centeredW A E B z + A * B * K -
    4 * D * A ^ 2 * E * (z - 2 * E * K / D) / (K * (1 + Real.sqrt ((-2 * A) / K)))))

private theorem linear_weighted_regular_identity {A E B z R K C T : ℝ}
    (hD : B - E ^ 2 ≠ 0) (hK : K ≠ 0) (hr : R ≠ 0) (hs : 1 + T ≠ 0)
    (hU : R ^ 2 * K = (B - E ^ 2) * z ^ 2)
    (hL : K + 2 * A = R ^ 2 - 2 * E * z)
    (hC : C * R = z * T) (hT : T = Real.sqrt ((-2 * A) / K)) (hT2 : T ^ 2 * K = -2 * A) :
    linearWeightedRegularPrimitive A E B z R K =
      linearWeightedNestedPrimitive A E B z R + (2 / (15 * B ^ 2)) * (4 * (B - E ^ 2) * A ^ 2 * E * C) := by
  unfold linearWeightedRegularPrimitive linearWeightedNestedPrimitive centeredW centeredY
  have h₁ : R * R * K = (B - E ^ 2) * z ^ 2 := by simpa [pow_two] using hU
  have h₂ : z * K * (1 + T) - C * R * K * (1 + T) =
      R * R * z - 2 * E * z ^ 2 := by
    rw [hC]
    linear_combination -z * hT2 + z * hL
  have h₃ : R ^ 2 * (z - 2 * E * K / (B - E ^ 2)) =
      z * K * (1 + T) - C * R * K * (1 + T) := by
    rw [h₂]; field_simp
    linear_combination -2 * E * hU
  have h₄ : R * (A * B * K) = (B - E ^ 2) * A * B * z ^ 2 / R := by
    field_simp
    linear_combination A * B * hU
  have h₅ : R * ((z - 2 * E * K / (B - E ^ 2)) / (K * (1 + T))) = z / R - C := by
    rw [← mul_div_assoc, div_eq_iff (mul_ne_zero hK hs)]
    apply (mul_right_inj' hr).mp
    calc
      R * (R * (z - 2 * E * K / (B - E ^ 2))) = R ^ 2 * (z - 2 * E * K / (B - E ^ 2)) := by ring
      _ = _ := by rw [h₃]; field_simp
  have H : R * (4 * (B - E ^ 2) * A ^ 2 * E * (z - 2 * E * K / (B - E ^ 2)) /
      (K * (1 + T))) = 4 * (B - E ^ 2) * A ^ 2 * E * (z / R - C) := by
    rw [← h₅]; ring
  rw [← hT]
  have hmain : R * ((3 * B ^ 2 * z ^ 2 + A * B * E * z + 2 * A ^ 2 * (B - 2 * E ^ 2)) + A * B * K -
      4 * (B - E ^ 2) * A ^ 2 * E * (z - 2 * E * K / (B - E ^ 2)) / (K * (1 + T))) =
      R * (3 * B ^ 2 * z ^ 2 + A * B * E * z + 2 * A ^ 2 * (B - 2 * E ^ 2)) +
        (B - E ^ 2) * A * B * z ^ 2 / R - 4 * (B - E ^ 2) * A ^ 2 * E * (z / R - C) := by
    rw [mul_sub, mul_add, h₄, H]
  dsimp only
  rw [hmain]
  ring

/-- A cancellation chart passes through the center without a jump. -/
theorem hasDerivAt_linearWeightedRegularPrimitive {A E B t : ℝ} {R K : ℝ → ℝ}
    (hD : B - E ^ 2 ≠ 0) (hA : 0 < (-2 * A) / (B - E ^ 2))
    (hK : ContinuousAt K t)
    (hn : ∀ᶠ x in 𝓝 t, 0 ≤ R x ∧ 0 < K x / (B - E ^ 2) ∧
      R x ^ 2 * K x = (B - E ^ 2) * x ^ 2 ∧ K x + 2 * A = R x ^ 2 - 2 * E * x)
    (hd : t ≠ 0 → HasDerivAt (fun x => linearWeightedNestedPrimitive A E B x (R x)) (t * R t) t) :
    HasDerivAt (fun x => linearWeightedRegularPrimitive A E B x (R x) (K x)) (t * R t) t := by
  have idR (x : ℝ) (hr : 0 ≤ R x) (hk : 0 < K x / (B - E ^ 2))
      (hu : R x ^ 2 * K x = (B - E ^ 2) * x ^ 2) :
      R x = |x| * Real.sqrt ((B - E ^ 2) / K x) := by
    have hKx : K x ≠ 0 := fun h => by simp [h] at hk
    have hh : 0 < (B - E ^ 2) / K x := by simpa [inv_div] using inv_pos.mpr hk
    have he : R x ^ 2 = (|x| * Real.sqrt ((B - E ^ 2) / K x)) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hh.le, ← mul_div_assoc]
      apply (eq_div_iff hKx).2
      linarith only [hu]
    exact (sq_eq_sq₀ hr (by positivity)).1 he
  by_cases ht : t = 0
  · subst t
    obtain ⟨hr, hk, hu, hl⟩ := hn.self_of_nhds
    have hR0 := idR 0 hr hk hu
    simp only [abs_zero, zero_mul] at hR0
    have hK0 : K 0 = -2 * A := by rw [hR0] at hl; linarith
    have hKn : K 0 ≠ 0 := fun h => by simp [h] at hk
    let W (x : ℝ) := (2 / (15 * B ^ 2)) * (centeredW A E B x + A * B * K x -
      4 * (B - E ^ 2) * A ^ 2 * E * (x - 2 * E * K x / (B - E ^ 2)) /
        (K x * (1 + Real.sqrt ((-2 * A) / K x))))
    have hW : ContinuousAt W 0 := by
      have hh : K 0 * (1 + Real.sqrt ((-2 * A) / K 0)) ≠ 0 :=
        mul_ne_zero hKn (by positivity)
      unfold W centeredW
      fun_prop (disch := assumption)
    have hw : W 0 = 0 := by
      have ha : -2 * A ≠ 0 := hK0 ▸ hKn
      simp only [W, centeredW, hK0, div_self ha, Real.sqrt_one]
      field_simp
      ring
    rw [zero_mul, hasDerivAt_iff_tendsto_slope]
    have hbound : Tendsto (fun x => Real.sqrt ((B - E ^ 2) / K x) * |W x|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x => Real.sqrt ((B - E ^ 2) / K x) * |W x|) 0 :=
        ((continuousAt_const.div hK hKn).sqrt).mul hW.abs
      simpa [hw] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with x h hx
    have hx0 : x ≠ 0 := hx
    have hval (y : ℝ) : linearWeightedRegularPrimitive A E B y (R y) (K y) = R y * W y := by
      unfold linearWeightedRegularPrimitive W; ring
    rw [slope_def_field, hval, hval, hR0, zero_mul, sub_zero, sub_zero, Real.norm_eq_abs, abs_div,
      abs_mul, abs_mul, idR x h.1 h.2.1 h.2.2.1, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp [abs_ne_zero.mpr hx0]; rfl
  · have hsign : ∀ᶠ x in 𝓝 t, (if 0 < x then (1 : ℝ) else -1) = (if 0 < t then 1 else -1) := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact (gt_mem_nhds h).mono fun x hx => by simp [h.not_gt, hx.not_gt]
      · exact (lt_mem_nhds h).mono fun x hx => by simp [h, hx]
    let C := (if 0 < t then (1 : ℝ) else -1) * Real.sqrt ((-2 * A) / (B - E ^ 2))
    apply ((hd ht).add_const ((2 / (15 * B ^ 2)) * (4 * (B - E ^ 2) * A ^ 2 * E * C))).congr_of_eventuallyEq
    filter_upwards [hn, hsign, continuousAt_id.eventually_ne ht] with x ⟨hr, hk, hu, hl⟩ hsg hx
    have hKx : K x ≠ 0 := fun e => by simp [e] at hk
    have hr' := idR x hr hk hu
    have hh : 0 < (B - E ^ 2) / K x := by simpa [inv_div] using inv_pos.mpr hk
    have hR' : R x ≠ 0 := by rw [hr']; exact mul_ne_zero (abs_ne_zero.mpr hx) (Real.sqrt_pos.2 hh).ne'
    have hprod : (-2 * A) / (B - E ^ 2) * ((B - E ^ 2) / K x) = (-2 * A) / K x := by field_simp
    have hT : 0 ≤ (-2 * A) / K x := by rw [← hprod]; positivity
    have hC : C * R x = x * Real.sqrt ((-2 * A) / K x) := by
      unfold C
      rw [← hsg, hr', ← mul_mul_mul_comm, ← Real.sqrt_mul hA.le, hprod]
      congr 1
      split_ifs with h
      · simp [abs_of_pos h]
      · simp [abs_of_nonpos (le_of_not_gt h)]
    exact (linear_weighted_regular_identity hD hKx hR' (by positivity) hu hl hC rfl
      (by rw [Real.sq_sqrt hT, div_mul_cancel₀ _ hKx]))

/-- If the centered constant vanishes, homogeneity gives a primitive even at zero. -/
theorem hasDerivAt_linear_weighted_zero_primitive {E c f t : ℝ} (hc : 0 ≤ c) :
    let R (x : ℝ) := Real.sqrt (E * x + f * Real.sqrt (c * x ^ 2))
    HasDerivAt (fun x => (2 / 5 : ℝ) * x ^ 2 * R x) (t * R t) t := by
  intro R
  by_cases ht : t = 0
  · subst t
    have hR : Continuous R := by unfold R; fun_prop
    rw [zero_mul, hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun x => (2 / 5 : ℝ) * x * R x) (𝓝[≠] 0) (𝓝 0) := by
      have h : ContinuousAt (fun x => (2 / 5 : ℝ) * x * R x) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp only [slope_def_field, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, sub_zero]
    field_simp
  · have heq : ∀ᶠ x in 𝓝 t, R x = Real.sqrt (x / t) * R t := by
      have hp : ∀ᶠ x in 𝓝 t, 0 < x / t :=
        (continuousAt_id.div_const t) (lt_mem_nhds (by simp [ht] : (0 : ℝ) < t / t))
      filter_upwards [hp] with x hx
      have hxt : x / t * t = x := div_mul_cancel₀ _ ht
      have H : f * Real.sqrt (c * x ^ 2) = (x / t) * (f * Real.sqrt (c * t ^ 2)) := by
        rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
        nth_rw 1 [← hxt]
        rw [abs_mul, abs_of_pos hx]; ring
      unfold R
      rw [H, show E * x + x / t * (f * √(c * t ^ 2)) = x / t * (E * t + f * √(c * t ^ 2)) by
        linear_combination -E * hxt, Real.sqrt_mul hx.le]
    have hs := (Real.hasDerivAt_sqrt (show t / t ≠ 0 by simp [ht])).comp (h := fun x : ℝ => x / t) t ((hasDerivAt_id' t).div_const t)
    have hrd : HasDerivAt R (R t / (2 * t)) t := by
      refine ((hs.const_mul (R t)).congr_deriv ?_).congr_of_eventuallyEq (heq.mono fun _ hx => by simpa [Function.comp_apply, mul_comm] using hx)
      simp only [id_eq, div_self ht, Real.sqrt_one, one_mul]
      ring
    refine (((hasDerivAt_id t).pow 2).const_mul (2 / 5 : ℝ) |>.mul hrd).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]; field_simp; ring

/-- A nonnegative quadratic in a real neighborhood cannot vanish there unless it has a double root. -/
theorem centered_quadratic_pos {A E B t : ℝ} (hA : A ≠ 0) (hD : B - E ^ 2 ≠ 0)
    (hN : ∀ᶠ x in 𝓝 t, 0 ≤ A ^ 2 + 2 * A * E * x + B * x ^ 2) :
    0 < A ^ 2 + 2 * A * E * t + B * t ^ 2 := by
  refine lt_of_le_of_ne hN.self_of_nhds (Ne.symm ?_)
  intro h0
  let Q (x : ℝ) := A ^ 2 + 2 * A * E * x + B * x ^ 2
  have hM : IsLocalMin Q t := hN.mono fun x hx => by rw [show Q t = 0 from h0]; exact hx
  have hQ : HasDerivAt Q (2 * (A * E + B * t)) t := by
    convert ((((hasDerivAt_id' t).const_mul (2 * A * E)).add ((hasDerivAt_id' t).pow 2 |>.const_mul B)).const_add (A ^ 2)) using 1
    · funext; unfold Q; simp only [Pi.add_apply, Pi.pow_apply]; ring
    · ring
  have h := hM.hasDerivAt_eq_zero hQ
  have H : A ^ 2 * (B - E ^ 2) = 0 := by linear_combination B * h0 - (A * E + B * t) * h / 2
  exact (mul_ne_zero (pow_ne_zero _ hA) hD) H

/-- Differentiate the ordinary primitive at a real point where both roots are nonzero. -/
theorem hasDerivAt_linearWeightedNestedPrimitive_real {A E B f t : ℝ} (hB : B ≠ 0) (hf : f ≠ 0)
    (hQt : 0 < A ^ 2 + 2 * A * E * t + B * t ^ 2)
    (hUt : 0 < A + E * t + f * Real.sqrt ((A ^ 2 + 2 * A * E * t + B * t ^ 2) / f ^ 2)) :
    let R (x : ℝ) := Real.sqrt (A + E * x + f * Real.sqrt ((A ^ 2 + 2 * A * E * x + B * x ^ 2) / f ^ 2))
    HasDerivAt (fun x => linearWeightedNestedPrimitive A E B x (R x)) (t * R t) t := by
  intro R
  let Q (x : ℝ) := (A ^ 2 + 2 * A * E * x + B * x ^ 2) / f ^ 2
  let V (x : ℝ) := f * Real.sqrt (Q x)
  have hQ : HasDerivAt Q ((2 * (A * E + B * t)) / f ^ 2) t := by
    convert (((((hasDerivAt_id' t).const_mul (2 * A * E)).add ((hasDerivAt_id' t).pow 2 |>.const_mul B)).const_add (A ^ 2)).div_const (f ^ 2)) using 1
    · funext; unfold Q; simp only [Pi.add_apply, Pi.pow_apply]; ring
    · ring
  have hqp : 0 < Q t := div_pos hQt (sq_pos_of_ne_zero hf)
  have hS := Real.sqrt_pos.2 hqp
  have hV : HasDerivAt V ((A * E + B * t) / V t) t := by
    refine (((Real.hasDerivAt_sqrt hqp.ne').comp t hQ).const_mul f).congr_deriv ?_
    unfold V
    field_simp [hS.ne']
  have hU := (((hasDerivAt_id' t).const_mul E).const_add A).add hV
  have hR : HasDerivAt R ((E + (A * E + B * t) / V t) / (2 * R t)) t := by
    convert (Real.hasDerivAt_sqrt hUt.ne').comp t hU using 1
    · funext; unfold R V Q; simp [Function.comp_apply, add_comm]
    · unfold R V Q; ring
  have hv : V t ^ 2 = A ^ 2 + 2 * A * E * t + B * t ^ 2 := by
    unfold V Q
    rw [mul_pow, Real.sq_sqrt hqp.le]; dsimp [Q]; field_simp
  exact hasDerivAt_linearWeightedNestedPrimitive hB (mul_ne_zero hf hS.ne') (Real.sqrt_pos.2 hUt).ne'
    hv (Real.sq_sqrt hUt.le) hR

end OSR.Toolkit
