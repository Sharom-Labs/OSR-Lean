module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicLegendre
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace OSR.RubiExtension.Trinomials.CubicChart

open CubicLegendre
open Real (sqrt)

noncomputable section

def distance (r α β : ℝ) : ℝ := sqrt ((r - α) ^ 2 + β ^ 2)
def orientation (c : ℝ) : ℝ := c / |c|
def coordinate (c r α β w : ℝ) : ℝ := r + orientation c * distance r α β * w ^ 2

def modulus (c r α β : ℝ) : ℝ :=
  (1 - orientation c * (r - α) / distance r α β) / 2

def scale (c r α β : ℝ) : ℝ := sqrt (|c| * distance r α β ^ 3)
def sheet (c r α β w : ℝ) : ℝ := scale c r α β * w * radical (modulus c r α β) w

def cubic (c r α β u : ℝ) : ℝ := c * (u - r) * ((u - α) ^ 2 + β ^ 2)

private theorem distance_pos {r α β : ℝ} (hβ : β ≠ 0) : 0 < distance r α β :=
  Real.sqrt_pos.2 (by positivity)

private theorem orientation_sq {c : ℝ} (hc : c ≠ 0) : orientation c ^ 2 = 1 := by
  unfold orientation
  rw [div_pow, sq_abs, div_self (pow_ne_zero _ hc)]

private theorem mul_orientation {c : ℝ} (hc : c ≠ 0) : c * orientation c = |c| := by
  unfold orientation
  field_simp [abs_ne_zero.2 hc]
  rw [sq_abs]

theorem modulus_range {c r α β : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) :
    0 < modulus c r α β ∧ modulus c r α β < 1 := by
  have h : 0 < distance r α β := distance_pos hβ
  have hn : (orientation c * (r - α)) ^ 2 < distance r α β ^ 2 := by
    rw [mul_pow, orientation_sq hc, one_mul, distance, Real.sq_sqrt (by positivity)]
    linarith [sq_pos_of_ne_zero hβ]
  have ha : |orientation c * (r - α)| < distance r α β := by
    refine lt_of_not_ge fun hge => ?_
    have hge' := sq_le_sq' (by linarith [abs_nonneg (orientation c * (r - α))]) hge
    rw [sq_abs] at hge'
    linarith
  obtain ⟨ha, hb⟩ := abs_lt.1 ha
  have hc' : -1 < orientation c * (r - α) / distance r α β := (lt_div_iff₀ h).2 (by linarith)
  have hd' : orientation c * (r - α) / distance r α β < 1 := (div_lt_one h).2 hb
  unfold modulus
  constructor <;> linarith

theorem radical_pos {k w : ℝ} (hk : k < 1) : 0 < radical k w := by
  rw [radical_eq]
  exact mul_pos (by positivity) (Real.sqrt_pos.2
    (OSR.Heads.realEllipticDomain_of_lt_one hk (amplitude w)).pos)

/-- The signed real sheet covers either sign of `w` and extends through the real root. -/
theorem sheet_sq {c r α β : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) (w : ℝ) :
    sheet c r α β w ^ 2 = cubic c r α β (coordinate c r α β w) := by
  let h := distance r α β
  let σ := orientation c
  let k := modulus c r α β
  have hD : h ^ 2 = (r - α) ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hk : k < 1 := (modulus_range (r := r) (α := α) hc hβ).2
  have hp : 0 < h := distance_pos hβ
  have hh : h ≠ 0 := hp.ne'
  have hR : radical k w ^ 2 = (1 + w ^ 2) ^ 2 - 4 * k * w ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.1 (radical_pos (w := w) hk)).le
  have hσ : σ ^ 2 = 1 := orientation_sq hc
  have hC : c * σ = |c| := mul_orientation hc
  have hScale : scale c r α β ^ 2 = |c| * h ^ 3 := Real.sq_sqrt (by positivity)
  change (scale c r α β * w * radical k w) ^ 2 =
    c * (r + σ * h * w ^ 2 - r) * ((r + σ * h * w ^ 2 - α) ^ 2 + β ^ 2)
  rw [mul_pow, mul_pow, hScale, hR, add_sub_cancel_left]
  rw [show c * (σ * h * w ^ 2) = |c| * h * w ^ 2 by rw [mul_assoc, ← mul_assoc c, hC, mul_assoc]]
  have he : h ^ 2 * ((1 + w ^ 2) ^ 2 - 4 * k * w ^ 2) = (r + σ * h * w ^ 2 - α) ^ 2 + β ^ 2 := by
    dsimp only [k, modulus]
    change h ^ 2 * ((1 + w ^ 2) ^ 2 - 4 * ((1 - σ * (r - α) / h) / 2) * w ^ 2) = _
    field_simp [hh]
    linear_combination 2 * hD - (2 * h ^ 2 * w ^ 4) * hσ
  linear_combination |c| * h * w ^ 2 * he

/-- Away from the real root the signed coordinate gives `du/W`; its right side is
also regular at the center `w=0` and serves as the pulled-back differential. -/
theorem kernel_pullback {c r α β w : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) (hw : w ≠ 0) :
    (2 * orientation c * distance r α β * w) / sheet c r α β w =
      (orientation c * distance r α β / scale c r α β) *
        (2 / radical (modulus c r α β) w) := by
  have h : 0 < distance r α β := distance_pos hβ
  have hS : 0 < scale c r α β := Real.sqrt_pos.2 (mul_pos (abs_pos.2 hc) (pow_pos h _))
  have hR := radical_pos (w := w) (modulus_range (r := r) (α := α) hc hβ).2
  unfold sheet
  field_simp [hS.ne', hR.ne', hw]

/-- Invert the cubic coordinate on the positive radical sheet. -/
theorem inverse_chart {c r α β u : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0)
    (hp : 0 < cubic c r α β u) :
    let q := orientation c * distance r α β
    let toW := fun t => sqrt ((t - r) / q)
    let w := toW u
    0 < (u - r) / q ∧ 0 < w ∧ coordinate c r α β w = u ∧
      sqrt (cubic c r α β u) = sheet c r α β w ∧
      HasStrictDerivAt toW (1 / (2 * q * w)) u := by
  intro q toW w
  have hd := distance_pos (r := r) (α := α) hβ
  have hq : q ≠ 0 := mul_ne_zero (div_ne_zero hc (abs_ne_zero.2 hc)) hd.ne'
  have hcq : 0 < c * q := by
    change 0 < c * (orientation c * distance r α β)
    rw [← mul_assoc, mul_orientation hc]
    exact mul_pos (abs_pos.2 hc) hd
  have hfirst : 0 < c * (u - r) := pos_of_mul_pos_left hp (by
    change 0 ≤ (u - α) ^ 2 + β ^ 2
    positivity)
  have hpos : 0 < (u - r) / q := by
    rw [← mul_div_mul_left (u - r) q hc]
    exact div_pos hfirst hcq
  have hw : 0 < w := Real.sqrt_pos.2 hpos
  have hu : coordinate c r α β w = u := by
    change r + q * sqrt ((u - r) / q) ^ 2 = u
    rw [Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hq]
    ring
  have hsheet : 0 < sheet c r α β w :=
    mul_pos (mul_pos (Real.sqrt_pos.2 (mul_pos (abs_pos.2 hc) (pow_pos hd _))) hw)
      (radical_pos (modulus_range hc hβ).2)
  have hY : sqrt (cubic c r α β u) = sheet c r α β w := by
    rw [← hu, ← sheet_sq hc hβ, Real.sqrt_sq hsheet.le]
  refine ⟨hpos, hw, hu, hY, ?_⟩
  have hz : HasStrictDerivAt (fun t => (t - r) / q) q⁻¹ u := by
    simpa only [div_eq_mul_inv, one_mul, id_eq] using
      HasStrictDerivAt.mul_const ((hasStrictDerivAt_id u).sub_const r) q⁻¹
  refine (hz.sqrt hpos.ne').congr_deriv ?_
  change q⁻¹ / (2 * w) = _
  field_simp [hq, hw.ne']


/-- The polynomial derivative needed when pulling back an algebraic correction. -/
def cubicSlope (c r α β u : ℝ) : ℝ :=
  c * (((u - α) ^ 2 + β ^ 2) + 2 * (u - r) * (u - α))

/-- Transport an algebraic correction provided by Hermite reduction. The
formula is regular at the real branch point, where division by the sheet
itself would give the wrong result. -/
theorem correction_pullback {c r α β w a' : ℝ} {A : ℝ → ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0)
    (hA : HasDerivAt A a' (coordinate c r α β w)) :
    let u := coordinate c r α β w
    let q := orientation c * distance r α β
    let g := scale c r α β
    let H := radical (modulus c r α β) w
    HasDerivAt (fun v => A (coordinate c r α β v) * sheet c r α β v)
      ((cubic c r α β u * a' + cubicSlope c r α β u * A u / 2) * ((q / g) * (2 / H))) w := by
  intro u q g H
  let k := modulus c r α β
  have hH : 0 < H := radical_pos (modulus_range (r := r) (α := α) hc hβ).2
  have hg : 0 < g := Real.sqrt_pos.2 (mul_pos (abs_pos.2 hc) (pow_pos (distance_pos hβ) _))
  have hU : HasDerivAt (coordinate c r α β) (2 * q * w) w := by
    change HasDerivAt (fun v => r + q * v ^ 2) _ w
    refine (((hasDerivAt_pow 2 w).const_mul q).const_add r).congr_deriv ?_
    simp; ring
  have hP : HasDerivAt (cubic c r α β) (cubicSlope c r α β u) u := by
    rw [show cubic c r α β = (fun v => c * ((v - r) * ((v - α) ^ 2 + β ^ 2))) by
      funext v; unfold cubic; ring]
    refine ((((hasDerivAt_id u).sub_const r).fun_mul
      ((((hasDerivAt_id u).sub_const α).fun_pow 2).add_const (β ^ 2))).const_mul c).congr_deriv ?_
    dsimp [cubicSlope]
    ring
  have hRad (v : ℝ) (hv : 0 < radical k v) : DifferentiableAt ℝ (radical k) v := by
    apply DifferentiableAt.sqrt (by fun_prop)
    exact (Real.sqrt_pos.1 hv).ne'
  have hY : DifferentiableAt ℝ (sheet c r α β) w :=
    ((hasDerivAt_const w g).differentiableAt.fun_mul (hasDerivAt_id w).differentiableAt).mul (hRad w hH)
  let Y := sheet c r α β w
  let M := (q / g) * (2 / H)
  have hYM : Y * M = 2 * q * w := by
    change (g * w * H) * ((q / g) * (2 / H)) = _
    field_simp [hg.ne', hH.ne']
  have hY' : HasDerivAt (sheet c r α β) (cubicSlope c r α β u / 2 * M) w := by
    by_cases hw : w = 0
    · have hu : u = r := by simp [u, coordinate, hw]
      have hH₀ : H = 1 := by simp [H, radical, hw]
      have hscale : g ^ 2 = q * cubicSlope c r α β u := by
        have hdist : distance r α β ^ 2 = (r - α) ^ 2 + β ^ 2 :=
          Real.sq_sqrt (by positivity)
        rw [show g ^ 2 = |c| * distance r α β ^ 3 from Real.sq_sqrt (mul_nonneg (abs_nonneg _) (pow_nonneg (distance_pos hβ).le _)), hu]
        dsimp only [q, cubicSlope]
        rw [show orientation c * distance r α β * (c * (((r - α) ^ 2 + β ^ 2) +
          2 * (r - r) * (r - α))) = (c * orientation c) * distance r α β *
          ((r - α) ^ 2 + β ^ 2) by ring, mul_orientation hc, ← hdist]
        ring
      have ht := (((hasDerivAt_id w).const_mul g).fun_mul (hRad w hH).hasDerivAt)
      refine ht.congr_deriv ?_
      change g * 1 * H + g * id w * deriv (radical k) w = cubicSlope c r α β u / 2 * M
      simp only [M, hH₀, hw, id_eq, mul_zero, zero_mul, zero_add, add_zero, div_one, mul_one]
      field_simp [hg.ne']
      nlinarith [hscale]
    · have hy₀ : Y ≠ 0 := mul_ne_zero (mul_ne_zero hg.ne' hw) hH.ne'
      have hcomp : HasDerivAt (fun v => sheet c r α β v ^ 2)
          (cubicSlope c r α β u * (2 * q * w)) w := by
        simp_rw [sheet_sq hc hβ]
        exact hP.comp w hU
      have heq := (hY.hasDerivAt.fun_pow 2).unique hcomp
      refine hY.hasDerivAt.congr_deriv ?_
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hy₀)
      change (2 * Y) * _ = _
      have heq' : 2 * Y * deriv (sheet c r α β) w = cubicSlope c r α β u * (2 * q * w) := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using heq
      rw [heq', ← hYM]
      ring
  refine ((hA.comp w hU).fun_mul hY').congr_deriv ?_
  change _ = (cubic c r α β u * a' + cubicSlope c r α β u * A u / 2) * M
  rw [← sheet_sq hc hβ w, ← hYM]
  change a' * (Y * M) * Y + A u * (cubicSlope c r α β u / 2 * M) =
    (Y ^ 2 * a' + cubicSlope c r α β u * A u / 2) * M
  ring

/-- The cubic chart acts on the entire reduced differential, not just its third-kind term. -/
theorem terminal_pullback {c r α β h₀ h₁ h₂ s w : ℝ} {J : ℝ → ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0)
    (hJ : HasDerivAt (J ∘ amplitude)
      (2 / ((w ^ 2 - s) * radical (modulus c r α β) w)) w) :
    let k := modulus c r α β
    let q := orientation c * distance r α β
    let g := scale c r α β
    HasDerivAt (fun x => (q / g) * ((h₀ + r * h₁) * first k (amplitude x) +
      q * h₁ * second k (amplitude x) + (h₂ / q) * J (amplitude x)))
      ((q / g) * (h₀ + h₁ * (r + q * w ^ 2) + (h₂ / q) / (w ^ 2 - s)) *
        (2 / radical k w)) w := by
  let k := modulus c r α β
  let q := orientation c * distance r α β
  let g := scale c r α β
  have hk := (modulus_range (r := r) (α := α) hc hβ).2
  refine (((((amplitude_first hk (w := w)).const_mul (h₀ + r * h₁)).fun_add
    ((amplitude_second hk (w := w)).const_mul (q * h₁))).fun_add
    (hJ.const_mul (h₂ / q))).const_mul (q / g)).congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The pole selector is total on the nonbranch pole locus, and never selects a
branch-pole formula: those poles have already been removed. -/
theorem third_kind_on_chart {k s w : ℝ} (hk : 0 < k) (hK : k < 1) (hs : s ≠ 0)
    (hw : w ^ 2 ≠ s) :
    (s = -1 ∧ HasDerivAt (minusOne k ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w) ∨
    (s = 1 ∧ HasDerivAt (plusOne k ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w) ∨
    (s < 0 ∧ s ≠ -1 ∧ HasDerivAt (negative k s ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w) ∨
    (0 < s ∧ s ≠ 1 ∧ HasDerivAt (positive k s ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w) := by
  rcases eq_or_ne s (-1) with rfl | hsMinus
  · exact Or.inl ⟨rfl, amplitude_minusOne hk hK⟩
  rcases eq_or_ne s 1 with rfl | hsPlus
  · exact Or.inr (Or.inl ⟨rfl, amplitude_plusOne hK hw⟩)
  rcases lt_or_gt_of_ne hs with h | h
  · have hn : characteristic s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    exact Or.inr (Or.inr (Or.inl ⟨h, hsMinus, amplitude_negative (hn.trans_lt hk) hK h hsMinus⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, hsPlus, amplitude_positive hK h hsPlus hw⟩))

/-- The reduced polynomial part is integrated through the real root in the
signed coordinate, including when the pole term is absent. -/
theorem polynomial_pullback {c r α β h₀ h₁ w : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) :
    let k := modulus c r α β
    let q := orientation c * distance r α β
    let g := scale c r α β
    HasDerivAt (fun x => (q / g) * ((h₀ + r * h₁) * first k (amplitude x) +
      q * h₁ * second k (amplitude x)))
      ((q / g) * (h₀ + h₁ * (r + q * w ^ 2)) * (2 / radical k w)) w := by
  let k := modulus c r α β
  let q := orientation c * distance r α β
  let g := scale c r α β
  have hk := (modulus_range (r := r) (α := α) hc hβ).2
  refine ((((amplitude_first hk (w := w)).const_mul (h₀ + r * h₁)).fun_add
    ((amplitude_second hk (w := w)).const_mul (q * h₁))).const_mul (q / g)).congr_deriv ?_
  simp only [div_eq_mul_inv]
  ring

/-- Identify the derivative with the entire reduced differential in the original
cubic coordinate, away from the root. At the root use `terminal_pullback`. -/
theorem reduced_differential {c r α β h₀ h₁ h₂ w : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) (hw : w ≠ 0) :
    let q := orientation c * distance r α β
    let g := scale c r α β
    let s := -r / q
    let u := coordinate c r α β w
    (q / g) * (h₀ + h₁ * u + (h₂ / q) / (w ^ 2 - s)) * (2 / radical (modulus c r α β) w) =
      (h₀ + h₁ * u + h₂ / u) * ((2 * q * w) / sheet c r α β w) := by
  dsimp only
  have hq : orientation c * distance r α β ≠ 0 :=
    mul_ne_zero (div_ne_zero hc (abs_ne_zero.2 hc)) (distance_pos hβ).ne'
  have h := kernel_pullback (r := r) (α := α) hc hβ hw
  rw [show 2 * (orientation c * distance r α β) * w = 2 * orientation c * distance r α β * w by ring, h]
  have hu : coordinate c r α β w = (orientation c * distance r α β) *
      (w ^ 2 - -r / (orientation c * distance r α β)) := by
    unfold coordinate
    rw [mul_sub, mul_div_cancel₀ _ hq]
    ring
  rw [div_div, ← hu]
  ring

/-- A derivative in the signed chart transfers to the positive radical sheet
at every point where the original cubic differential is defined. -/
private theorem pullback_positive_sheet {c r α β u n : ℝ} {F : ℝ → ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0) (hp : 0 < cubic c r α β u)
    (hF : let q := orientation c * distance r α β
      let w := sqrt ((u - r) / q)
      HasDerivAt F ((q / scale c r α β) * n * (2 / radical (modulus c r α β) w)) w) :
    HasDerivAt (fun v => F (sqrt ((v - r) / (orientation c * distance r α β))))
      (n / sqrt (cubic c r α β u)) u := by
  let q := orientation c * distance r α β
  let w := sqrt ((u - r) / q)
  let g := scale c r α β
  let k := modulus c r α β
  obtain ⟨-, hw, -, hY, hD⟩ := inverse_chart hc hβ hp
  have hq : q ≠ 0 := mul_ne_zero (div_ne_zero hc (abs_ne_zero.2 hc)) (distance_pos hβ).ne'
  have hg : g ≠ 0 := (Real.sqrt_pos.2 (mul_pos (abs_pos.2 hc) (pow_pos (distance_pos hβ) _))).ne'
  have hR := (radical_pos (w := w) (modulus_range (r := r) (α := α) hc hβ).2).ne'
  have hw' : w ≠ 0 := hw.ne'
  refine (hF.comp u hD.hasDerivAt).congr_deriv ?_
  change ((q / g) * n * (2 / radical k w)) * (1 / (2 * q * w)) = _
  rw [hY]
  change _ = n / (g * w * radical k w)
  field_simp [hq, hg, hR, hw']

/-- The two polynomial moments cover the entire positive sheet, including
when zero is a branch point and no third-kind moment is needed. -/
theorem positive_sheet_polynomial {c r α β u h₀ h₁ : ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0) (hp : 0 < cubic c r α β u) :
    let k := modulus c r α β
    let q := orientation c * distance r α β
    let g := scale c r α β
    let θ := fun v => amplitude (sqrt ((v - r) / q))
    HasDerivAt (fun v => (q / g) * ((h₀ + r * h₁) * first k (θ v) + q * h₁ * second k (θ v)))
      ((h₀ + h₁ * u) / sqrt (cubic c r α β u)) u := by
  intro k q g θ
  obtain ⟨-, -, hcoord, -, -⟩ := inverse_chart hc hβ hp
  have hcoord' : r + q * sqrt ((u - r) / q) ^ 2 = u := hcoord
  refine pullback_positive_sheet (F := fun w => (q / g) * ((h₀ + r * h₁) * first k (amplitude w) +
    q * h₁ * second k (amplitude w))) hc hβ hp ?_
  have hh := polynomial_pullback (r := r) (α := α) (w := sqrt ((u - r) / q)) (h₀ := h₀) (h₁ := h₁) hc hβ
  change HasDerivAt _ ((q / g) * (h₀ + h₁ * (r + q * sqrt ((u - r) / q) ^ 2)) *
    (2 / radical k (sqrt ((u - r) / q)))) _ at hh
  rw [hcoord'] at hh
  exact hh

/-- If the reduced differential also has a simple nonbranch pole, exactly
one of the four real pole cases applies wherever the source is defined. -/
theorem positive_sheet_with_pole {c r α β u v h₀ h₁ h₂ : ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0) (hp : 0 < cubic c r α β u) (hv : v ≠ r) (hu : u ≠ v) :
    let k := modulus c r α β
    let q := orientation c * distance r α β
    let g := scale c r α β
    let s := (v - r) / q
    let θ := fun t => amplitude (sqrt ((t - r) / q))
    ∃ J : ℝ → ℝ,
      (s = -1 ∧ J = minusOne k ∨ s = 1 ∧ J = plusOne k ∨
        s < 0 ∧ s ≠ -1 ∧ J = negative k s ∨ 0 < s ∧ s ≠ 1 ∧ J = positive k s) ∧
      HasDerivAt (fun t => (q / g) * ((h₀ + r * h₁) * first k (θ t) +
        q * h₁ * second k (θ t) + (h₂ / q) * J (θ t)))
        ((h₀ + h₁ * u + h₂ / (u - v)) / sqrt (cubic c r α β u)) u := by
  intro k q g s θ
  let w := sqrt ((u - r) / q)
  obtain ⟨-, -, hcoord, -, -⟩ := inverse_chart hc hβ hp
  have hcoord' : r + q * w ^ 2 = u := hcoord
  have hq : q ≠ 0 := mul_ne_zero (div_ne_zero hc (abs_ne_zero.2 hc)) (distance_pos hβ).ne'
  have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.2 hv) hq
  have hlin : q * (w ^ 2 - s) = u - v := by
    dsimp only [s]
    rw [mul_sub, mul_div_cancel₀ _ hq, ← hcoord']
    ring
  have hw : w ^ 2 ≠ s := by
    intro h
    rw [h, sub_self, mul_zero] at hlin
    exact sub_ne_zero.2 hu hlin.symm
  obtain ⟨hk₀, hk₁⟩ := modulus_range (r := r) (α := α) hc hβ
  have finish (J : ℝ → ℝ) (hJ : HasDerivAt (J ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w) :
      HasDerivAt (fun t => (q / g) * ((h₀ + r * h₁) * first k (θ t) +
        q * h₁ * second k (θ t) + (h₂ / q) * J (θ t)))
        ((h₀ + h₁ * u + h₂ / (u - v)) / sqrt (cubic c r α β u)) u := by
    refine pullback_positive_sheet (F := fun x => (q / g) * ((h₀ + r * h₁) * first k (amplitude x) +
      q * h₁ * second k (amplitude x) + (h₂ / q) * J (amplitude x))) hc hβ hp ?_
    have hh := terminal_pullback (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hc hβ hJ
    change HasDerivAt _ ((q / g) * (h₀ + h₁ * (r + q * w ^ 2) + (h₂ / q) / (w ^ 2 - s)) *
      (2 / radical k w)) w at hh
    rw [hcoord', div_div, hlin] at hh
    exact hh
  rcases third_kind_on_chart (w := w) hk₀ hk₁ hs hw with ⟨minus, hJ⟩ | ⟨plus, hJ⟩ | ⟨neg, ex, hJ⟩ | ⟨pos, ex, hJ⟩
  · exact ⟨_, .inl ⟨minus, rfl⟩, finish _ hJ⟩
  · exact ⟨_, .inr (.inl ⟨plus, rfl⟩), finish _ hJ⟩
  · exact ⟨_, .inr (.inr (.inl ⟨neg, ex, rfl⟩)), finish _ hJ⟩
  · exact ⟨_, .inr (.inr (.inr ⟨pos, ex, rfl⟩)), finish _ hJ⟩

end

end OSR.RubiExtension.Trinomials.CubicChart
