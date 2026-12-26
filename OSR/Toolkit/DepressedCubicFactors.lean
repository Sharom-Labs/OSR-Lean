module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # Linear and quadratic factors of the depressed cubic

Picking a zero instead of solving Cardano's formula avoids the parameter cuts
on that formula. No restriction on the discriminant is needed to find a zero. -/

namespace OSR.Toolkit

open Polynomial Set

section
variable {K : Type*} [CommRing K]

/-- Synthetic division by a known zero of the cubic. -/
theorem depressed_cubic_factor {a b d r : K} (hr : a + b * r + d * r ^ 3 = 0) (x : K) :
    (x - r) * (b + d * (x ^ 2 + r * x + r ^ 2)) = a + b * x + d * x ^ 3 := by
  linear_combination -hr

end

private theorem exists_depressed_cubic_root_real_pos (a b : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℝ, a + b * r + d * r ^ 3 = 0 := by
  let M := 1 + (|a| + |b|) / d
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hMp : 0 ≤ M := by linarith
  have hb : |a| + |b| ≤ d * M := by dsimp [M]; field_simp; nlinarith
  have hsq : 1 ≤ M ^ 2 := by nlinarith
  have hbound : |a| + |b| * M ≤ d * M ^ 3 := by
    have ha := mul_le_mul_of_nonneg_left hM (abs_nonneg a)
    have hc := mul_le_mul_of_nonneg_right hb hMp
    have he := mul_le_mul_of_nonneg_left hM (mul_nonneg hd.le (sq_nonneg M))
    nlinarith
  let f := fun x : ℝ => a + b * x + d * x ^ 3
  have hC : Continuous f := by dsimp [f]; fun_prop
  have hleft : f (-M) ≤ 0 := by
    dsimp [f]; nlinarith [le_abs_self a, mul_le_mul_of_nonneg_right (neg_le_abs b) hMp]
  have hright : 0 ≤ f M := by
    dsimp [f]; nlinarith [neg_le_abs a, mul_le_mul_of_nonneg_right (neg_le_abs b) hMp]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hC.continuousOn ⟨hleft, hright⟩
  exact ⟨r, hr⟩

/-- There is a real zero for every real nondegenerate depressed cubic. -/
theorem exists_depressed_cubic_root_real (a b : ℝ) {d : ℝ} (hd : d ≠ 0) :
    ∃ r : ℝ, a + b * r + d * r ^ 3 = 0 := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · obtain ⟨r, hr⟩ := exists_depressed_cubic_root_real_pos (-a) (-b) (neg_pos.mpr hn)
    exact ⟨r, by linear_combination -hr⟩
  · exact exists_depressed_cubic_root_real_pos a b hp

/-- There is a complex zero for every complex nondegenerate depressed cubic. -/
theorem exists_depressed_cubic_root_complex (a b : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∃ r : ℂ, a + b * r + d * r ^ 3 = 0 := by
  let P : ℂ[X] := C a + C b * X + C d * X ^ 3
  have hp : P.coeff 3 = d := by simp [P, coeff_C_mul, coeff_X_pow, coeff_add, coeff_X, coeff_C]
  have hdeg : P.natDegree ≠ 0 := fun h => hd (hp.symm.trans (coeff_eq_zero_of_natDegree_lt (by omega)))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (hdeg ∘ natDegree_eq_of_degree_eq_some)
  exact ⟨r, by simpa [Polynomial.IsRoot, P] using hr⟩

end OSR.Toolkit
