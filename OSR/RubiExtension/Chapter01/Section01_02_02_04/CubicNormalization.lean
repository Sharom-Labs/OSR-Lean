module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicChart
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # The unsplit quartic pair in the cubic coordinate

Move the branch point of the binomial to infinity. This leaves the
conjugate pair as a single quadratic and the branch point from `x²` as
one linear factor. The signed coordinate uses `x` times a positive
factor, so it does not acquire a cusp at `x = 0`.
-/
namespace OSR.RubiExtension.Trinomials.CubicNormalization

open Real (sqrt)
open Filter Topology
open CubicChart

noncomputable section

def quad (a b c t : ℝ) : ℝ := a + b * t + c * t ^ 2
def linear (d e t : ℝ) : ℝ := d + e * t
def reciprocal (d e x : ℝ) : ℝ := e / linear d e (x ^ 2)
def anchor (d e : ℝ) : ℝ := -d / e
def center (a b c t : ℝ) : ℝ := -(b + 2 * c * t) / (2 * quad a b c t)
def height (a b c t : ℝ) : ℝ := sqrt (4 * a * c - b ^ 2) / (2 * quad a b c t)

theorem quad_pos {a b c : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (t : ℝ) :
    0 < quad a b c t := by
  have h : 0 < (2 * c * t + b) ^ 2 + (4 * a * c - b ^ 2) := by positivity
  have h₁ : (2 * c * t + b) ^ 2 + (4 * a * c - b ^ 2) = 4 * c * quad a b c t := by
    unfold quad
    ring
  rw [h₁] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- On the unsplit locus, a positive value forces a positive leading coefficient. -/
theorem leading_pos {a b c t : ℝ} (hΔ : b ^ 2 < 4 * a * c) (ht : 0 < quad a b c t) : 0 < c := by
  have h : 0 < (2 * c * t + b) ^ 2 + (4 * a * c - b ^ 2) := by positivity
  have h₁ : (2 * c * t + b) ^ 2 + (4 * a * c - b ^ 2) = 4 * (c * quad a b c t) := by
    unfold quad
    ring
  rw [h₁] at h
  exact pos_of_mul_pos_left (pos_of_mul_pos_right h (by norm_num)) ht.le

theorem height_pos {a b c t : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) :
    0 < height a b c t := div_pos (Real.sqrt_pos.2 (sub_pos.2 hΔ)) (by positivity [quad_pos hc hΔ t])

private theorem completed_square {a b c t : ℝ} (hA : quad a b c t ≠ 0)
    (hΔ : b ^ 2 < 4 * a * c) (u : ℝ) :
    quad a b c t * ((u - center a b c t) ^ 2 + height a b c t ^ 2) =
      quad a b c t * u ^ 2 + (b + 2 * c * t) * u + c := by
  unfold center height
  rw [div_pow (sqrt _), Real.sq_sqrt (sub_nonneg.2 hΔ.le)]
  field_simp [hA]
  unfold quad
  ring

/-- The factorization of the transformed polynomial, before any Hermite step. -/
theorem reciprocal_cubic {a b c d e : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) (he : e ≠ 0) (u : ℝ) :
    let τ := anchor d e
    cubic (-d * quad a b c τ) (e / d) (center a b c τ) (height a b c τ) u =
      e * (τ * u + 1) * (quad a b c τ * u ^ 2 + (b + 2 * c * τ) * u + c) := by
  dsimp only
  unfold cubic
  rw [show -d * quad a b c (anchor d e) * (u - e / d) =
    (e * (anchor d e * u + 1)) * quad a b c (anchor d e) by
      unfold anchor
      field_simp [hd, he]
      ring, mul_assoc, completed_square (quad_pos hc hΔ _).ne' hΔ]

/-- The product of the original real radicals is the sheet, not an
independent choice of a square root after changing variables. -/
theorem reciprocal_sheet_sq {a b c d e x : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) (he : e ≠ 0) (hD : 0 < linear d e (x ^ 2)) :
    let τ := anchor d e
    let u := reciprocal d e x
    (u ^ 2 * x * sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2))) ^ 2 =
      cubic (-d * quad a b c τ) (e / d) (center a b c τ) (height a b c τ) u := by
  dsimp only
  rw [reciprocal_cubic hc hΔ hd he, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hD.le, Real.sq_sqrt (quad_pos hc hΔ _).le]
  unfold reciprocal anchor linear quad at *
  field_simp [he, hD.ne']
  ring

def signedScale (d e r α β : ℝ) : ℝ := sqrt (e ^ 2 / (|d| * distance r α β))
def signed (d e r α β x : ℝ) : ℝ := signedScale d e r α β * x / sqrt (linear d e (x ^ 2))

private theorem distance_positive {r α β : ℝ} (hβ : β ≠ 0) : 0 < distance r α β := by
  unfold distance
  positivity

theorem signedScale_positive {d e r α β : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (hβ : β ≠ 0) :
    0 < signedScale d e r α β := by
  unfold signedScale
  exact Real.sqrt_pos.2 (div_pos (sq_pos_of_ne_zero he) (mul_pos (abs_pos.2 hd) (distance_positive hβ)))

/-- This identity includes the branch point `x = 0` when it lies in the source. -/
theorem signed_coordinate {d e A α β x : ℝ} (hd : d ≠ 0) (hA : 0 < A)
    (hβ : β ≠ 0) (hD : 0 < linear d e (x ^ 2)) :
    coordinate (-d * A) (e / d) α β (signed d e (e / d) α β x) = reciprocal d e x := by
  let l := distance (e / d) α β
  have hl : l ≠ 0 := (distance_positive hβ).ne'
  have ha : |d| ≠ 0 := abs_ne_zero.2 hd
  have ho : orientation (-d * A) = -d / |d| := by
    unfold orientation
    rw [abs_mul, abs_neg, abs_of_pos hA]
    field_simp [ha, hA.ne']
  have hsq : signedScale d e (e / d) α β ^ 2 = e ^ 2 / (|d| * l) := by
    unfold signedScale
    exact Real.sq_sqrt (by positivity [distance_positive (r := e / d) (α := α) hβ])
  unfold coordinate signed reciprocal
  rw [ho, div_pow, mul_pow, hsq, Real.sq_sqrt hD.le]
  change e / d + -d / |d| * l * (e ^ 2 / (|d| * l) * x ^ 2 / linear d e (x ^ 2)) = _
  have hAbs : |d| * |d| = d * d := by simpa only [pow_two] using sq_abs d
  field_simp [hd, ha, hl, hD.ne']
  unfold linear
  linear_combination (e ^ 2 * x ^ 2) * hAbs

/-- The signed map is locally invertible at every regular source point.
In particular its derivative does not disappear at the center. -/
theorem signed_derivative {d e r α β x : ℝ} (hD : 0 < linear d e (x ^ 2)) :
    HasDerivAt (signed d e r α β)
      (signedScale d e r α β * d / (linear d e (x ^ 2) * sqrt (linear d e (x ^ 2)))) x := by
  have h₁ : HasDerivAt (fun v : ℝ => linear d e (v ^ 2)) (e * (2 * x ^ 1)) x :=
    by simpa [linear] using (((hasDerivAt_id x).pow 2).const_mul e).const_add d
  have h₂ := h₁.sqrt hD.ne'
  have hY := (Real.sqrt_pos.2 hD).ne'
  refine ((((hasDerivAt_id x).const_mul (signedScale d e r α β)).fun_div h₂ hY)).congr_deriv ?_
  simp only [pow_one, mul_one, id_eq]
  field_simp [hY, hD.ne']
  rw [show sqrt (linear d e (x ^ 2)) ^ 2 = linear d e (x ^ 2) from Real.sq_sqrt hD.le]
  unfold linear
  ring

theorem signed_strict_deriv {d e r α β x : ℝ} (hD : 0 < linear d e (x ^ 2)) :
    HasStrictDerivAt (signed d e r α β)
      (signedScale d e r α β * d / (linear d e (x ^ 2) * sqrt (linear d e (x ^ 2)))) x := by
  have hCont : Continuous (fun v : ℝ => linear d e (v ^ 2)) := by unfold linear; fun_prop
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun v : ℝ =>
    signedScale d e r α β * d / (linear d e (v ^ 2) * sqrt (linear d e (v ^ 2)))) ?_ ?_
  · have hNear : ∀ᶠ v in 𝓝 x, 0 < linear d e (v ^ 2) := (isOpen_lt continuous_const hCont).mem_nhds hD
    exact hNear.mono fun _ hv => signed_derivative hv
  · exact continuousAt_const.div (hCont.continuousAt.mul hCont.continuousAt.sqrt)
      (mul_ne_zero hD.ne' (Real.sqrt_pos.2 hD).ne')

/-- The actual sheet of the input radical pair is the signed chart sheet. -/
theorem signed_sheet {a b c d e x : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) (he : e ≠ 0) (hD : 0 < linear d e (x ^ 2)) :
    let τ := anchor d e
    let C := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let u := reciprocal d e x
    sheet C r α β (signed d e r α β x) =
      u ^ 2 * x * sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2)) := by
  intro τ C r α β u
  let w := signed d e r α β x
  have hA : 0 < quad a b c τ := quad_pos hc hΔ τ
  have hβ : β ≠ 0 := (height_pos hc hΔ).ne'
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) hA.ne'
  have hu : u ≠ 0 := div_ne_zero he hD.ne'
  have hCoord : coordinate C r α β w = u := signed_coordinate hd hA hβ hD
  have hSq : sheet C r α β w ^ 2 =
      (u ^ 2 * x * sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2))) ^ 2 := by
    rw [sheet_sq hC hβ w, hCoord]
    exact (reciprocal_sheet_sq hc hΔ hd he hD).symm
  let B := u ^ 2 * sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2))
  let K := signedScale d e r α β / sqrt (linear d e (x ^ 2))
  let G := scale C r α β * K * CubicLegendre.radical (modulus C r α β) w
  have hB : 0 < B := mul_pos (mul_pos (sq_pos_of_ne_zero hu) (Real.sqrt_pos.2 hD))
    (Real.sqrt_pos.2 (quad_pos hc hΔ _))
  have hK : 0 < K := div_pos (signedScale_positive hd he hβ) (Real.sqrt_pos.2 hD)
  have hg : 0 < scale C r α β := by
    unfold scale
    positivity [distance_positive (r := r) (α := α) hβ]
  have hG : 0 < G := mul_pos (mul_pos hg hK)
    (radical_pos (modulus_range hC hβ).2)
  have hS : sheet C r α β w = G * x := by
    unfold sheet G K
    conv_lhs => arg 1; arg 2; unfold w signed
    ring
  have hR : u ^ 2 * x * sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2)) = B * x := by
    unfold B
    ring
  rw [hS, hR] at hSq ⊢
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hSq with h | h
  · exact h
  · have hz : (G + B) * x = 0 := by linear_combination h
    rcases mul_eq_zero.1 hz with hz | hz
    · linarith
    · simp [hz]

/-- Pull back the normalized cubic kernel all the way to the two original
radicals. This form has no division by `x` and includes the center. -/
theorem signed_kernel {a b c d e x : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) (he : e ≠ 0) (hD : 0 < linear d e (x ^ 2)) :
    let τ := anchor d e
    let C := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let w := signed d e r α β x
    let q := orientation C * distance r α β
    let g := scale C r α β
    (q / g) * (2 / CubicLegendre.radical (modulus C r α β) w) *
      (signedScale d e r α β * d / (linear d e (x ^ 2) * sqrt (linear d e (x ^ 2)))) =
      -2 / (sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2))) := by
  intro τ C r α β w q g
  let K := signedScale d e r α β
  let D := fun v : ℝ => linear d e (v ^ 2)
  let T := fun v : ℝ => quad a b c (v ^ 2)
  let u := reciprocal d e
  let R := fun v : ℝ => CubicLegendre.radical (modulus C r α β) (signed d e r α β v)
  have hβ : β ≠ 0 := (height_pos hc hΔ).ne'
  have hA : 0 < quad a b c τ := quad_pos hc hΔ _
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) hA.ne'
  have hL : 0 < distance r α β := distance_positive hβ
  have hK : 0 < K := signedScale_positive hd he hβ
  have hY : 0 < sqrt (D x) := Real.sqrt_pos.2 hD
  have hT : 0 < sqrt (T x) := Real.sqrt_pos.2 (quad_pos hc hΔ _)
  have hg : 0 < g := by
    change 0 < sqrt (|C| * distance r α β ^ 3)
    positivity
  have hR : 0 < R x := radical_pos (modulus_range hC hβ).2
  have key (v : ℝ) (hv : 0 < D v) (hv₀ : v ≠ 0) : g * K * R v = u v ^ 2 * D v * sqrt (T v) := by
    have hS := signed_sheet hc hΔ hd he hv
    change g * (K * v / sqrt (D v)) * R v = u v ^ 2 * v * sqrt (D v) * sqrt (T v) at hS
    have hvY := (Real.sqrt_pos.2 hv).ne'
    field_simp [hvY] at hS
    rw [Real.sq_sqrt hv.le] at hS
    simpa only [mul_comm (D v) (u v ^ 2)] using hS
  have hkey : g * K * R x = u x ^ 2 * D x * sqrt (T x) := by
    by_cases hx : x = 0
    · have hDc : Continuous D := by unfold D linear; fun_prop
      have hTc : Continuous T := by unfold T quad; fun_prop
      have huc : ContinuousAt u x := continuousAt_const.div hDc.continuousAt hD.ne'
      have hwc := (signed_derivative (r := r) (α := α) (β := β) hD).continuousAt
      have hRc : ContinuousAt R x := by unfold R CubicLegendre.radical; fun_prop
      have hLeft : ContinuousAt (fun v => g * K * R v) x := continuousAt_const.mul hRc
      have hRight : ContinuousAt (fun v => u v ^ 2 * D v * sqrt (T v)) x :=
        ((huc.pow 2).mul hDc.continuousAt).mul hTc.continuousAt.sqrt
      apply tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin x ({x}ᶜ))
        (hLeft.tendsto.mono_left nhdsWithin_le_nhds) (hRight.tendsto.mono_left nhdsWithin_le_nhds)
      have hdNear : ∀ᶠ v in 𝓝 x, 0 < D v := (isOpen_lt continuous_const hDc).mem_nhds hD
      filter_upwards [hdNear.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with v hv hv₀
      exact key v hv (by simpa [hx] using hv₀)
    · exact key x hD hx
  have hq : q * K ^ 2 * d = -e ^ 2 := by
    have hAbs : |d| ^ 2 = d ^ 2 := sq_abs d
    have hq₀ : orientation C = -d / |d| := by
      unfold orientation C
      rw [abs_mul, abs_neg, abs_of_pos hA]
      field_simp [abs_ne_zero.2 hd, hA.ne']
    dsimp only [q, K]
    rw [hq₀, signedScale, Real.sq_sqrt (by positivity)]
    field_simp [abs_ne_zero.2 hd, hL.ne']
    linear_combination hAbs
  have hDn : D x ≠ 0 := hD.ne'
  have hrel : g * K * R x * D x = e ^ 2 * sqrt (T x) := by
    rw [hkey]
    change (e / D x) ^ 2 * D x * sqrt (T x) * D x = _
    field_simp [hDn]
  change (q / g) * (2 / R x) * (K * d / (D x * sqrt (D x))) = -2 / (sqrt (D x) * sqrt (T x))
  field_simp [hg.ne', hR.ne', hDn, hY.ne', hT.ne']
  apply mul_left_cancel₀ hK.ne'
  linear_combination sqrt (T x) * hq + hrel

/-- The reciprocal chart's pole has the slope's sign. Its magnitude is
`|e|/(|d|*L)`, so the exceptional cases are tested on a constant. -/
theorem reciprocal_pole_parameter {a b c d e : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) :
    let τ := anchor d e
    let C := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let L := distance r α β
    (-r) / (orientation C * L) = e / (|d| * L) := by
  intro τ C r α β L
  have hT : 0 < quad a b c τ := quad_pos hc hΔ _
  have hL : 0 < L := distance_positive (height_pos hc hΔ).ne'
  have hσ : orientation C = -d / |d| := by
    unfold orientation C
    rw [abs_mul, abs_neg, abs_of_pos hT]
    field_simp [abs_ne_zero.2 hd, hT.ne']
  rw [hσ]
  unfold r
  field_simp [hd, abs_ne_zero.2 hd, hL.ne']
  linear_combination e * sq_abs d

/-- On the unsplit literal biquadratic chart the normalized pole lies
strictly outside `[-1,1]`. The sign still comes from the original slope. -/
theorem reciprocal_literal_pole_magnitude {a c d e : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : d ≠ 0) (he : e ≠ 0) :
    let τ := anchor d e
    let C := -d * quad a 0 c τ
    let r := e / d
    let α := center a 0 c τ
    let β := height a 0 c τ
    let s := (-r) / (orientation C * distance r α β)
    s ^ 2 = 1 + (c / a) * (d / e) ^ 2 ∧ 1 < |s| := by
  intro τ C r α β s
  have hΔ : (0 : ℝ) ^ 2 < 4 * a * c := by norm_num; positivity
  let A := quad a 0 c τ
  let L := distance r α β
  have hA : 0 < A := quad_pos hc hΔ _
  have hL : 0 < L := distance_positive (height_pos hc hΔ).ne'
  have hAL : A * L ^ 2 = a * r ^ 2 := by
    have h := completed_square hA.ne' hΔ r
    change A * ((r - α) ^ 2 + β ^ 2) = A * r ^ 2 + (0 + 2 * c * τ) * r + c at h
    have hL₂ : L ^ 2 = (r - α) ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    rw [hL₂, h]
    dsimp [A, quad, τ, anchor, r]
    field_simp [hd, he]
    ring
  have hden : (|d| * L) ^ 2 * A = a * e ^ 2 := by
    rw [mul_pow, sq_abs, mul_assoc, mul_comm (L ^ 2), hAL]
    dsimp only [r]
    rw [div_pow]
    field_simp [hd]
  have hs : s = e / (|d| * L) := reciprocal_pole_parameter hc hΔ hd
  have hs₂ : s ^ 2 = A / a := by
    rw [hs, div_pow]
    apply (div_eq_div_iff (pow_ne_zero _ (mul_ne_zero (abs_ne_zero.2 hd) hL.ne')) ha.ne').2
    linear_combination -hden
  refine ⟨?_, ?_⟩
  · rw [hs₂]
    dsimp [A, quad, τ, anchor]
    rw [neg_div, neg_sq, zero_mul, add_zero]
    field_simp [ha.ne']
  · have hτ : τ ≠ 0 := div_ne_zero (neg_ne_zero.2 hd) he
    have hlt : 1 < A / a := by
      apply (lt_div_iff₀ ha).2
      simpa [A, quad] using mul_pos hc (sq_pos_of_ne_zero hτ)
    rw [← hs₂, ← sq_abs] at hlt
    by_contra! hh
    nlinarith [mul_nonneg (abs_nonneg s) (sub_nonneg.2 hh)]

/-- Apply the written third-kind terminals after reduction, at the original
source point. The remaining nonbranch pole is at `u = 0`, not at the
center `x = 0`. -/
theorem reduced_terminal {a b c d e x h₀ h₁ h₂ : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) (he : e ≠ 0) (hD : 0 < linear d e (x ^ 2)) :
    let τ := anchor d e
    let C := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let k := modulus C r α β
    let q := orientation C * distance r α β
    let g := scale C r α β
    let s := -r / q
    let u := reciprocal d e x
    ∃ J ∈ [CubicLegendre.minusOne k, CubicLegendre.plusOne k,
        CubicLegendre.negative k s, CubicLegendre.positive k s],
      HasDerivAt (fun v =>
        let φ := CubicLegendre.amplitude (signed d e r α β v)
        (q / g) * ((h₀ + r * h₁) * CubicLegendre.first k φ + q * h₁ * CubicLegendre.second k φ + (h₂ / q) * J φ))
        ((h₀ + h₁ * u + h₂ / u) * (-2 / (sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2))))) x := by
  intro τ C r α β k q g s u
  let w := signed d e r α β x
  have hA : 0 < quad a b c τ := quad_pos hc hΔ _
  have hβ : β ≠ 0 := (height_pos hc hΔ).ne'
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) hA.ne'
  have hr : r ≠ 0 := div_ne_zero he hd
  have hq : q ≠ 0 := mul_ne_zero (div_ne_zero hC (abs_ne_zero.2 hC)) (distance_positive hβ).ne'
  have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.2 hr) hq
  have hu₀ : u ≠ 0 := div_ne_zero he hD.ne'
  have hk : 0 < k ∧ k < 1 := modulus_range hC hβ
  have hu : r + q * w ^ 2 = u := signed_coordinate hd hA hβ hD
  have hu' : q * (w ^ 2 - s) = u := by
    unfold s
    rw [mul_sub, mul_div_cancel₀ _ hq, ← hu]
    ring
  have hw : w ^ 2 ≠ s := by
    intro h
    exact hu₀ (by simpa [h] using hu'.symm)
  obtain ⟨J, hJmem, hJ⟩ : ∃ J ∈ [CubicLegendre.minusOne k, CubicLegendre.plusOne k,
      CubicLegendre.negative k s, CubicLegendre.positive k s], HasDerivAt (J ∘ CubicLegendre.amplitude)
        (2 / ((w ^ 2 - s) * CubicLegendre.radical k w)) w := by
    rcases third_kind_on_chart hk.1 hk.2 hs hw with h | h | h | h
    · exact ⟨_, by simp, h.2⟩
    · exact ⟨_, by simp, h.2⟩
    · exact ⟨_, by simp, h.2.2⟩
    · exact ⟨_, by simp, h.2.2⟩
  have hTerm := terminal_pullback (r := r) (α := α) (w := w)
    (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hC hβ hJ
  have hComp := hTerm.comp x (signed_derivative (r := r) (α := α) (β := β) hD)
  refine ⟨J, hJmem, hComp.congr_deriv ?_⟩
  change (q / g) * (h₀ + h₁ * (r + q * w ^ 2) + (h₂ / q) / (w ^ 2 - s)) *
    (2 / CubicLegendre.radical k w) * _ = _
  rw [hu, div_div, hu']
  have hK := signed_kernel hc hΔ hd he hD
  change (q / g) * (2 / CubicLegendre.radical k w) * _ = _ at hK
  rw [← hK]
  ring

/-- Rational numerator for the shared reduction. Its variable is the cubic
coordinate, so the quadratic branch factor need not be split over ℝ. -/
def numerator (a b c d e f : ℝ) (j k l : ℤ) (u : ℝ) : ℝ :=
  let t := anchor d e + 1 / u;
  -(f ^ 2) ^ j * t ^ j * (e / u) ^ k * (quad a b c t) ^ l / 2

/-- Exact factors for the shared reduction: the real branch factor, the
unsplit quadratic branch factor, and the only possible nonbranch divisor `u`. -/
def factoredNumerator (a b c d e f : ℝ) (j k l : ℤ) (u : ℝ) : ℝ :=
  let τ := anchor d e
  let α := center a b c τ
  let β := height a b c τ
  let B := (u - α) ^ 2 + β ^ 2
  let n : ℤ := -(j + k + 2 * l)
  (-((f ^ 2 * τ) ^ j) * e ^ k * (quad a b c τ) ^ l / 2) * (u - e / d) ^ j * B ^ l * u ^ n


theorem factored_numerator_eq {a b c d e f u : ℝ} {j k l : ℤ} (hc : 0 < c)
    (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0) (hu : u ≠ 0) :
    factoredNumerator a b c d e f j k l u = numerator a b c d e f j k l u := by
  let τ := anchor d e
  have ht : τ + 1 / u = τ * (u - e / d) / u := by
    unfold τ anchor
    field_simp [hd, he, hu]
    ring
  have hT : quad a b c (τ + 1 / u) =
      quad a b c τ * ((u - center a b c τ) ^ 2 + height a b c τ ^ 2) / u ^ 2 := by
    rw [completed_square (quad_pos hc hΔ τ).ne' hΔ]
    unfold quad
    field_simp [hu]
    ring
  unfold factoredNumerator numerator
  dsimp only
  change _ = -(f ^ 2) ^ j * (τ + 1 / u) ^ j * (e / u) ^ k * (quad a b c (τ + 1 / u)) ^ l / 2
  rw [hT, ht]
  simp only [mul_zpow, div_zpow, zpow_neg, zpow_add₀ hu, zpow_mul, zpow_ofNat]
  ring

/-- The reciprocal chart's possible infinity pole is not on the radical's
branch locus, while the two branch factors have no common zero. -/
theorem reciprocal_pole_separation {a b c d e : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) (he : e ≠ 0) :
    let τ := anchor d e
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    r ≠ 0 ∧ (∀ u : ℝ, 0 < (u - α) ^ 2 + β ^ 2) ∧
      cubic (-d * quad a b c τ) r α β 0 ≠ 0 := by
  intro τ r α β
  have hr : r ≠ 0 := div_ne_zero he hd
  have hb : 0 < β := height_pos hc hΔ
  have hB (u : ℝ) : 0 < (u - α) ^ 2 + β ^ 2 := by positivity
  refine ⟨hr, hB, ?_⟩
  unfold cubic
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hd) (quad_pos hc hΔ _).ne')
    (sub_ne_zero.2 (Ne.symm hr))) (hB 0).ne'

theorem numerator_at_reciprocal {a b c d e f x : ℝ} {j k l : ℤ}
    (he : e ≠ 0) (hD : 0 < linear d e (x ^ 2)) :
    numerator a b c d e f j k l (reciprocal d e x) =
      -((f * x) ^ (2 * j) * (linear d e (x ^ 2)) ^ k * (quad a b c (x ^ 2)) ^ l) / 2 := by
  have hInv : anchor d e + 1 / reciprocal d e x = x ^ 2 := by
    unfold anchor reciprocal
    field_simp [he, hD.ne']
    unfold linear
    ring
  have hdInv : e / reciprocal d e x = linear d e (x ^ 2) := by
    unfold reciprocal
    field_simp [he, hD.ne']
  unfold numerator
  simp only [hInv, hdInv, zpow_mul, zpow_ofNat, mul_pow, mul_zpow]
  ring

/-- Compose a primitive of the normalized weighted kernel with the signed
coordinate. A primitive obtained via the shared Hermite reduction can be
used here without any further branch choice. -/
theorem numerator_pullback {a b c d e f x : ℝ} {j k l : ℤ} {F : ℝ → ℝ}
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0)
    (hD : 0 < linear d e (x ^ 2)) :
    let τ := anchor d e
    let C := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let w := signed d e r α β x
    HasDerivAt F ((orientation C * distance r α β / scale C r α β) *
      (2 / CubicLegendre.radical (modulus C r α β) w) *
      numerator a b c d e f j k l (coordinate C r α β w)) w →
    HasDerivAt (F ∘ signed d e r α β)
      ((f * x) ^ (2 * j) * (linear d e (x ^ 2)) ^ k * (quad a b c (x ^ 2)) ^ l /
        (sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2)))) x := by
  intro τ C r α β w hF
  have hA : 0 < quad a b c τ := quad_pos hc hΔ _
  have hβ : β ≠ 0 := (height_pos hc hΔ).ne'
  rw [signed_coordinate (A := quad a b c τ) hd hA hβ hD, numerator_at_reciprocal he hD] at hF
  refine (hF.comp x (signed_derivative (r := r) (α := α) (β := β) hD)).congr_deriv ?_
  have h := signed_kernel hc hΔ hd he hD
  change (orientation C * distance r α β / scale C r α β) *
    (2 / CubicLegendre.radical (modulus C r α β) w) * _ = _ at h
  rw [mul_right_comm, h]
  ring

/-- Assemble the real primitive from a supplied Hermite decomposition. The
correction is evaluated on the signed sheet, not on the principal square
root of the cubic. The decomposition is applied in `u` before substitution. -/
theorem hermite_terminal {a b c d e f x h₀ h₁ h₂ A' : ℝ} {j k l : ℤ} {A : ℝ → ℝ}
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0)
    (hD : 0 < linear d e (x ^ 2)) :
    let τ := anchor d e
    let C := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let m := modulus C r α β
    let q := orientation C * distance r α β
    let g := scale C r α β
    let s := -r / q
    let u := reciprocal d e x
    HasDerivAt A A' u →
    numerator a b c d e f j k l u =
      cubic C r α β u * A' + cubicSlope C r α β u * A u / 2 + (h₀ + h₁ * u + h₂ / u) →
    ∃ J ∈ [CubicLegendre.minusOne m, CubicLegendre.plusOne m,
        CubicLegendre.negative m s, CubicLegendre.positive m s],
      HasDerivAt (fun v =>
        let w := signed d e r α β v
        let φ := CubicLegendre.amplitude w
        A (reciprocal d e v) * sheet C r α β w +
          (q / g) * ((h₀ + r * h₁) * CubicLegendre.first m φ +
            q * h₁ * CubicLegendre.second m φ + (h₂ / q) * J φ))
        (((f * x) ^ (2 * j) * (linear d e (x ^ 2)) ^ k * (quad a b c (x ^ 2)) ^ l) /
          (sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2)))) x := by
  intro τ C r α β m q g s u hA hDec
  let w := signed d e r α β
  have hβ : β ≠ 0 := (height_pos hc hΔ).ne'
  have hTτ := quad_pos hc hΔ τ
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) hTτ.ne'
  have hu : ∀ᶠ v in 𝓝 x, coordinate C r α β (w v) = reciprocal d e v := by
    have hDc : Continuous (fun v : ℝ => linear d e (v ^ 2)) := by unfold linear; fun_prop
    filter_upwards [(isOpen_lt continuous_const hDc).mem_nhds hD] with v hv
    exact signed_coordinate hd hTτ hβ hv
  have hA₀ : HasDerivAt A A' (coordinate C r α β (w x)) := hu.self_of_nhds.symm ▸ hA
  have hCorr := (correction_pullback hC hβ hA₀).comp x
    (signed_derivative (r := r) (α := α) (β := β) hD)
  have hK := signed_kernel hc hΔ hd he hD
  change (q / g * (2 / CubicLegendre.radical m (w x))) * _ = _ at hK
  have hCorr' : HasDerivAt (fun v => A (reciprocal d e v) * sheet C r α β (w v))
      ((cubic C r α β u * A' + cubicSlope C r α β u * A u / 2) *
        (-2 / (sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2))))) x := by
    apply (hCorr.congr_of_eventuallyEq (f₁ := fun v => A (reciprocal d e v) * sheet C r α β (w v)) ?_).congr_deriv
    · rw [show coordinate C r α β (w x) = u from hu.self_of_nhds, mul_assoc, hK]
    · filter_upwards [hu] with v hv
      simp only [Function.comp_apply, hv]
  obtain ⟨J, hMem, hJ⟩ := reduced_terminal (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hc hΔ hd he hD
  refine ⟨J, hMem, (hCorr'.fun_add hJ).congr_deriv ?_⟩
  rw [← add_mul, ← hDec, numerator_at_reciprocal he hD]
  ring

private theorem half_order {v q : ℝ} {k : ℤ} (hv : 0 < v) (hq : q + 1 / 2 = k) :
    v ^ q = v ^ k / sqrt v := by
  apply (eq_div_iff (Real.sqrt_pos.2 hv).ne').2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv, hq, Real.rpow_intCast]

/-- The signed kernel identity has exactly the half-order interpretation
of the source powers, including the integer weight at the center. -/
theorem source_half_orders {a b c d e f x m p q : ℝ} {j k l : ℤ}
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (hD : 0 < linear d e (x ^ 2))
    (hm : m = 2 * j) (hq : q + 1 / 2 = k) (hp : p + 1 / 2 = l) :
    (f * x) ^ m * (linear d e (x ^ 2)) ^ q * (quad a b c (x ^ 2)) ^ p =
      (f * x) ^ (2 * j) * (linear d e (x ^ 2)) ^ k * (quad a b c (x ^ 2)) ^ l /
        (sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2))) := by
  rw [show m = ((2 * j : ℤ) : ℝ) by push_cast; exact hm, Real.rpow_intCast,
    half_order hD hq, half_order (quad_pos hc hΔ _) hp]
  ring

end

end OSR.RubiExtension.Trinomials.CubicNormalization
