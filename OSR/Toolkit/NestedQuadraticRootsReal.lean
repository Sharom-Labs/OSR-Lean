module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OSR.Toolkit.NestedQuadraticRoots
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # The real primitive at an outer square-root zero -/

namespace OSR.Toolkit

open Filter Topology

noncomputable section

def nestedS (c d x : ℝ) : ℝ := Real.sqrt (c + d * x ^ 2)

def nestedR (a b c d x : ℝ) : ℝ := Real.sqrt (a + b * nestedS c d x)

theorem hasDerivAt_nestedR {a b c d x : ℝ} (hS : 0 < c + d * x ^ 2)
    (hR : 0 < a + b * nestedS c d x) :
    HasDerivAt (nestedR a b c d) (b * d * x / (2 * nestedS c d x * nestedR a b c d x)) x := by
  have hd := (Real.hasDerivAt_sqrt hS.ne').comp x (hasDerivAt_const_add_mul_square c d x)
  have h' := (Real.hasDerivAt_sqrt hR.ne').comp x ((hd.const_mul b).const_add a)
  refine h'.congr_deriv ?_
  change (1 / (2 * nestedR a b c d x)) * (b * (1 / (2 * nestedS c d x) * (2 * d * x))) = _
  field_simp

def nestedRootRegularized (a b c d x : ℝ) : ℝ :=
  let s₀ := -a / b
  let K := nestedS c d x + s₀
  (2 / 3) * x * nestedR a b c d x * (1 + a / (b * K * (1 + Real.sqrt (2 * s₀ / K))))

private theorem nested_root_factor {a b c d x : ℝ} (hb : b ≠ 0) (h : a ^ 2 = b ^ 2 * c)
    (hS : 0 ≤ c + d * x ^ 2) :
    (a + b * nestedS c d x) * (nestedS c d x + (-a / b)) = b * d * x ^ 2 := by
  have he := Real.sq_sqrt hS
  change nestedS c d x ^ 2 = _ at he
  field_simp
  linear_combination b ^ 2 * he - h

theorem nested_root_cancel_sign {a b c d t : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a ^ 2 = b ^ 2 * c) (hs₀ : 0 < -a / b)
    (hP : ∀ᶠ x in 𝓝 t, 0 ≤ c + d * x ^ 2 ∧ 0 ≤ a + b * nestedS c d x) : 0 < b * d := by
  obtain ⟨x, hx, h0⟩ := ((hP.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)).and
    (show ∀ᶠ x in 𝓝[≠] t, x ≠ 0 from by
      rcases eq_or_ne t 0 with rfl | ht
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds ht))).exists
  have hfact := nested_root_factor hb h hx.1
  have hn : 0 ≤ (a + b * nestedS c d x) * (nestedS c d x + (-a / b)) :=
    mul_nonneg hx.2 (add_nonneg (Real.sqrt_nonneg _) hs₀.le)
  rw [hfact] at hn
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hn (sq_pos_of_ne_zero h0)) (mul_ne_zero hb hd).symm

private theorem nested_root_regularized_eq {a b c d x : ℝ} (hb : b ≠ 0) (h : a ^ 2 = b ^ 2 * c)
    (hs₀ : 0 < -a / b) (hd : 0 < b * d) (hS : 0 < c + d * x ^ 2) (hx : x ≠ 0) :
    nestedRootRegularized a b c d x = (2 / 3) * (x * nestedR a b c d x + a * (x / nestedR a b c d x)) -
      (2 / 3) * a * (if 0 < x then 1 else -1) * Real.sqrt (2 * (-a / b) / (b * d)) := by
  let s₀ := -a / b
  let S := nestedS c d x
  let R := nestedR a b c d x
  let K := S + s₀
  let T := Real.sqrt (2 * s₀ / K)
  let J := Real.sqrt (2 * s₀ / (b * d))
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hs₀
  have hT : 0 < T := Real.sqrt_pos.2 (div_pos (by positivity) hK)
  have hJ : 0 < J := Real.sqrt_pos.2 (div_pos (by positivity) hd)
  have hf : (a + b * S) * K = b * d * x ^ 2 := nested_root_factor hb h hS.le
  have hU : 0 < a + b * S := by
    apply (mul_pos_iff_of_pos_right hK).1
    rw [hf]
    exact mul_pos hd (sq_pos_of_ne_zero hx)
  have hR : 0 < R := Real.sqrt_pos.2 hU
  have hR2 : R ^ 2 = a + b * S := Real.sq_sqrt hU.le
  have hT2 : T ^ 2 = 2 * s₀ / K := Real.sq_sqrt (div_pos (by positivity) hK).le
  have hJ2 : J ^ 2 = 2 * s₀ / (b * d) := Real.sq_sqrt (div_pos (by positivity) hd).le
  have hsquares : (x / R * T) ^ 2 = J ^ 2 := by
    rw [mul_pow, div_pow, hT2, hJ2, show x ^ 2 / R ^ 2 * (2 * s₀ / K) = (x ^ 2 * (2 * s₀)) / (R ^ 2 * K) by field_simp,
      hR2, hf]
    field_simp
  have hphase : x / R * T = (if 0 < x then 1 else -1) * J := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsquares with he | he
    · have hp : 0 < x := by
        have hp' : 0 < x / R * T := he ▸ hJ
        exact (div_pos_iff_of_pos_right hR).1 ((mul_pos_iff_of_pos_right hT).1 hp')
      simpa [hp] using he
    · have hn : ¬ 0 < x := fun hp => (neg_lt_zero.mpr hJ).not_gt (he ▸ mul_pos (div_pos hp hR) hT)
      simpa [hn] using he
  have hf' : (1 - T) * (b * K * (1 + T)) = R ^ 2 := by
    have hs : b * s₀ = -a := by dsimp [s₀]; field_simp
    calc
      _ = b * K * (1 - T ^ 2) := by ring
      _ = b * K - b * (2 * s₀) := by rw [hT2]; field_simp
      _ = a + b * S := by dsimp [K]; linear_combination -hs
      _ = _ := hR2.symm
  have hratio : x * R / (b * K * (1 + T)) = x / R * (1 - T) := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hb hK.ne') (by positivity)), mul_assoc, hf']
    field_simp
  change (2 / 3) * x * R * (1 + a / (b * K * (1 + T))) =
    (2 / 3) * (x * R + a * (x / R)) - (2 / 3) * a * (if 0 < x then 1 else -1) * J
  rw [mul_assoc ((2 / 3) * a), ← hphase, show
    (2 / 3) * (x * R + a * (x / R)) - (2 / 3) * a * (x / R * T) =
      (2 / 3) * (x * R + a * (x / R * (1 - T))) by ring, ← hratio]
  ring

theorem nested_root_regularized_deriv {a b c d t : ℝ} (hb : b ≠ 0) (h : a ^ 2 = b ^ 2 * c)
    (hs₀ : 0 < -a / b) (hd : 0 < b * d) (hS : 0 < c + d * t ^ 2) :
    HasDerivAt (nestedRootRegularized a b c d) (nestedR a b c d t) t := by
  by_cases ht : t = 0
  · subst t
    let s₀ := -a / b
    let K := fun x => nestedS c d x + s₀
    let C := fun x => (2 / 3) * nestedR a b c d x * (1 + a / (b * K x * (1 + Real.sqrt (2 * s₀ / K x))))
    have hK (x : ℝ) : 0 < K x := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hs₀
    have hC : ContinuousAt C 0 := by
      have hS' : Continuous (nestedS c d) := by unfold nestedS; fun_prop
      have hR' : Continuous (nestedR a b c d) := by unfold nestedR; fun_prop
      have hK' : Continuous K := hS'.add continuous_const
      have hD' : ContinuousAt (fun x => 1 + Real.sqrt (2 * s₀ / K x)) 0 :=
        continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.div hK'.continuousAt (hK 0).ne'))
      exact (continuousAt_const.mul hR'.continuousAt).mul (continuousAt_const.add (continuousAt_const.div
        ((continuousAt_const.mul hK'.continuousAt).mul hD')
        (mul_ne_zero (mul_ne_zero hb (hK 0).ne') (by positivity))))
    have hR0 : nestedR a b c d 0 = 0 := by
      have hh : (a + b * nestedS c d 0) * K 0 = 0 := by
        simpa [K, s₀] using nested_root_factor (x := 0) hb h hS.le
      have := (mul_eq_zero.mp hh).resolve_right (hK 0).ne'
      simp only [nestedR, this, Real.sqrt_zero]
    rw [hR0, hasDerivAt_iff_tendsto_slope]
    have hc0 : C 0 = 0 := by simp [C, hR0]
    have hlim : Tendsto C (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [show (𝓝 0 : Filter ℝ) = 𝓝 (C 0) by rw [hc0]]
      exact hC.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    rw [slope_def_field]
    have hF (y : ℝ) : nestedRootRegularized a b c d y = y * C y := by
      unfold nestedRootRegularized C K s₀
      ring
    simp [hF, hx']
  · let R := nestedR a b c d
    let J := Real.sqrt (2 * (-a / b) / (b * d))
    let k : ℝ := (2 / 3) * a * (if 0 < t then 1 else -1) * J
    have hn : ∀ᶠ x in 𝓝 t, c + d * x ^ 2 > 0 :=
      (hasDerivAt_const_add_mul_square c d t).continuousAt (isOpen_lt' 0 |>.mem_nhds hS)
    have hn' : ∀ᶠ x in 𝓝 t, (0 < x ↔ 0 < t) ∧ x ≠ 0 := by
      rcases lt_or_gt_of_ne ht with hn | hp
      · filter_upwards [gt_mem_nhds hn] with x hx
        exact ⟨by simp [hx.not_gt, hn.not_gt], hx.ne⟩
      · filter_upwards [lt_mem_nhds hp] with x hx
        exact ⟨by simp [hx, hp], hx.ne'⟩
    have hU : 0 < a + b * nestedS c d t := by
      apply (mul_pos_iff_of_pos_right (b := nestedS c d t + (-a / b))
        (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hs₀)).1
      rw [nested_root_factor hb h hS.le]
      exact mul_pos hd (sq_pos_of_ne_zero ht)
    have hp : HasDerivAt (fun y => (2 / 3) * (y * R y + a * (y / R y))) (R t) t :=
      hasDerivAt_nested_quadratic_root_ratio h (Real.sq_sqrt hS.le) (Real.sq_sqrt hU.le)
        (Real.sqrt_pos.2 hS).ne' (Real.sqrt_pos.2 hU).ne' (hasDerivAt_nestedR hS hU)
    refine (hp.sub_const k).congr_of_eventuallyEq ?_
    filter_upwards [hn, hn'] with x hx hsign
    simp only [nested_root_regularized_eq hb h hs₀ hd hx hsign.2, hsign.1, R, k, J]


end

end OSR.Toolkit
