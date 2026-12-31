module

public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace OSR.RubiExtension.Trinomials.CubicLegendre

open OSR.Heads Filter Topology
open Real (sin cos sqrt arctan log)

noncomputable section

def radicand (k θ : ℝ) : ℝ := 1 - k * sin θ ^ 2
def delta (k θ : ℝ) : ℝ := sqrt (radicand k θ)
def sineRatio (k θ : ℝ) : ℝ := sin θ / delta k θ

def kernel (k s θ : ℝ) : ℝ :=
  (1 + cos θ) / ((1 - s - (1 + s) * cos θ) * delta k θ)

private theorem pos_rad {k : ℝ} (hk : k < 1) (θ : ℝ) : 0 < radicand k θ :=
  (realEllipticDomain_of_lt_one hk θ).pos

private theorem sq_delta {k θ : ℝ} (hk : k < 1) : delta k θ ^ 2 = radicand k θ :=
  Real.sq_sqrt (pos_rad hk θ).le

private theorem pos_delta {k : ℝ} (hk : k < 1) (θ : ℝ) : 0 < delta k θ :=
  Real.sqrt_pos.2 (pos_rad hk θ)

private theorem delta_deriv {k θ : ℝ} (hk : k < 1) :
    HasDerivAt (delta k) (-k * sin θ * cos θ / delta k θ) θ := by
  have h := (((Real.hasDerivAt_sin θ).pow 2).const_mul k).const_sub 1
  refine (HasDerivAt.sqrt h (pos_rad hk θ).ne').congr_deriv ?_
  simp only [delta, radicand, Pi.pow_apply]
  ring

private theorem sineRatio_deriv {k θ : ℝ} (hk : k < 1) :
    HasDerivAt (sineRatio k) (cos θ / delta k θ ^ 3) θ := by
  have h := (Real.hasDerivAt_sin θ).fun_div (delta_deriv hk) (pos_delta hk θ).ne'
  refine h.congr_deriv ?_
  have he := sq_delta (θ := θ) hk
  unfold radicand at he
  field_simp [(pos_delta hk θ).ne']
  linear_combination cos θ * he

private theorem rational_eq {k θ j : ℝ} (hk : k < 1) :
    1 + j * sineRatio k θ ^ 2 = radicand (k - j) θ / delta k θ ^ 2 := by
  have he := sq_delta (θ := θ) hk
  unfold radicand at he ⊢
  unfold sineRatio
  field_simp [(pos_delta hk θ).ne']
  linear_combination he

def elementaryPos (j u : ℝ) : ℝ := arctan (sqrt j * u) / sqrt j

def elementaryNeg (j u : ℝ) : ℝ :=
  log ((1 + sqrt (-j) * u) / (1 - sqrt (-j) * u)) / (2 * sqrt (-j))

private theorem elementaryPos_deriv {j u : ℝ} (hj : 0 < j) :
    HasDerivAt (elementaryPos j) (1 + j * u ^ 2)⁻¹ u := by
  have hp := (Real.sqrt_pos.2 hj).ne'
  have h := ((Real.hasDerivAt_arctan (sqrt j * u)).comp u
    ((hasDerivAt_id' u).const_mul (sqrt j))).div_const (sqrt j)
  refine h.congr_deriv ?_
  have ha : 1 + (sqrt j * u) ^ 2 = 1 + j * u ^ 2 := by rw [mul_pow, Real.sq_sqrt hj.le]
  rw [ha]
  field_simp [hp]

private theorem elementaryNeg_deriv {j u : ℝ} (hj : j < 0) (h : 1 + j * u ^ 2 ≠ 0) :
    HasDerivAt (elementaryNeg j) (1 + j * u ^ 2)⁻¹ u := by
  let r := sqrt (-j)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr hj)).ne'
  have hs : r ^ 2 = -j := Real.sq_sqrt (neg_nonneg.mpr hj.le)
  have hab : (1 + r * u) * (1 - r * u) = 1 + j * u ^ 2 := by
    linear_combination -(u ^ 2) * hs
  have h1 := left_ne_zero_of_mul (hab.symm ▸ h)
  have h2 := right_ne_zero_of_mul (hab.symm ▸ h)
  have ha := ((hasDerivAt_id' u).const_mul r).const_add 1
  have hb := ((hasDerivAt_id' u).const_mul r).const_sub 1
  refine (((ha.fun_div hb h2).log (div_ne_zero h1 h2)).div_const (2 * r)).congr_deriv ?_
  simp only [id, mul_one]
  rw [← hab]
  field_simp [hr, h1, h2]
  ring

def minusOne (k θ : ℝ) : ℝ :=
  (realEllipticF θ k + elementaryPos k (sineRatio k θ)) / 2

def plusOne (k θ : ℝ) : ℝ :=
  -(realEllipticF θ k + elementaryNeg (k - 1) (sineRatio k θ)) / 2

theorem minusOne_deriv {k θ : ℝ} (hk : 0 < k) (hK : k < 1) :
    HasDerivAt (minusOne k) (kernel k (-1) θ) θ := by
  have hF := hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hK θ)
  have hL := (elementaryPos_deriv hk).comp θ (sineRatio_deriv hK)
  refine ((hF.fun_add hL).div_const 2).congr_deriv ?_
  change ( (delta k θ)⁻¹ + (1 + k * sineRatio k θ ^ 2)⁻¹ * (cos θ / delta k θ ^ 3)) / 2 = _
  rw [rational_eq hK]
  simp only [sub_self, radicand, zero_mul, sub_zero, kernel]
  field_simp [(pos_delta hK θ).ne']
  ring

theorem plusOne_deriv {k θ : ℝ} (hK : k < 1) (hpole : cos θ ≠ 0) :
    HasDerivAt (plusOne k) (kernel k 1 θ) θ := by
  have hF := hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hK θ)
  have hEq : 1 + (k - 1) * sineRatio k θ ^ 2 = cos θ ^ 2 / delta k θ ^ 2 := by
    rw [rational_eq hK, show k - (k - 1) = 1 by ring, radicand, one_mul, ← Real.cos_sq']
  have hL := (elementaryNeg_deriv (sub_neg.2 hK)
    (hEq ▸ div_ne_zero (pow_ne_zero _ hpole) (pow_ne_zero _ (pos_delta hK θ).ne'))).comp θ
      (sineRatio_deriv hK)
  refine ((hF.fun_add hL).neg.div_const 2).congr_deriv ?_
  change -((delta k θ)⁻¹ + (1 + (k - 1) * sineRatio k θ ^ 2)⁻¹ * (cos θ / delta k θ ^ 3)) / 2 = _
  rw [hEq]
  simp only [kernel]
  field_simp [(pos_delta hK θ).ne', hpole]
  ring

def characteristic (s : ℝ) : ℝ := (1 + s) ^ 2 / (4 * s)

def negative (k s θ : ℝ) : ℝ :=
  let b := 1 + s
  let a := 1 - s
  let n := characteristic s
  (-realEllipticF θ k) / b +
    2 * (a * realEllipticPi n θ k + b * elementaryPos (k - n) (sineRatio k θ)) /
      (b * (-4 * s))

private theorem product_identity {s θ : ℝ} (hs : s ≠ 0) :
    (-4 * s) * radicand (characteristic s) θ =
      (1 - s - (1 + s) * cos θ) * (1 - s + (1 + s) * cos θ) := by
  unfold characteristic radicand
  field_simp [hs]
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination ((1 + s) ^ 2) * h

theorem negative_deriv {k s θ : ℝ} (hk : characteristic s < k) (hK : k < 1) (hs : s < 0) (hs₁ : s ≠ -1) :
    HasDerivAt (negative k s) (kernel k s θ) θ := by
  let n := characteristic s
  have hb : 1 + s ≠ 0 := by intro h; apply hs₁; linarith
  have hn : n < 0 := div_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) (by linarith)
  have hB := (pos_rad (show n < 1 by linarith) θ).ne'
  have hδ := (pos_delta hK θ).ne'
  have hF := hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hK θ)
  have hP := hasDerivAt_realEllipticPi
    (n := n) ⟨realEllipticDomain_of_lt_one hK θ, hB, by intro h; linarith⟩
  have hL := (elementaryPos_deriv (show 0 < k - n by linarith)).comp θ (sineRatio_deriv hK)
  refine ((hF.neg.div_const (1 + s)).fun_add
    (((hP.const_mul (1 - s)).fun_add (hL.const_mul (1 + s))).const_mul 2 |>.div_const
      ((1 + s) * (-4 * s)))).congr_deriv ?_
  change -(delta k θ)⁻¹ / (1 + s) +
    2 * ((1 - s) * (radicand n θ * delta k θ)⁻¹ +
      (1 + s) * ((1 + (k - n) * sineRatio k θ ^ 2)⁻¹ * (cos θ / delta k θ ^ 3))) /
        ((1 + s) * (-4 * s)) = _
  rw [rational_eq hK, show k - (k - n) = n by ring]
  have hprod := product_identity (θ := θ) hs.ne
  change (-4 * s) * radicand n θ = _ at hprod
  have hh : (1 - s - (1 + s) * cos θ) ≠ 0 :=
    left_ne_zero_of_mul (hprod ▸ mul_ne_zero (by linarith) hB)
  unfold kernel
  field_simp [hδ, hB, hb, hs.ne, hh]
  linear_combination 2 * hprod

/-- The sum-of-squares form removes the reflected pole without taking the sign of the amplitude. -/
def logArgument (k n l θ : ℝ) : ℝ :=
  let R := radicand (k / n) θ
  let v := sqrt (n - k) * sineRatio k θ
  let z := cos θ
  (R * (1 + v) ^ 2 + (z + l * v) ^ 2) / ((z - l * v) ^ 2 + R * (1 - v) ^ 2)

def poleLog (k n l θ : ℝ) : ℝ := log (logArgument k n l θ) / (2 * sqrt (n - k))

theorem logArgument_pos {k n l θ : ℝ} (hk : k < 1) (hn : 1 < n) (hzl : cos θ ≠ l) :
    0 < logArgument k n l θ := by
  let R := radicand (k / n) θ
  let v := sqrt (n - k) * sineRatio k θ
  let z := cos θ
  have hR : 0 < R := pos_rad ((div_lt_one (by linarith)).2 (by linarith)) θ
  change 0 < (R * (1 + v) ^ 2 + (z + l * v) ^ 2) /
    ((z - l * v) ^ 2 + R * (1 - v) ^ 2)
  apply div_pos
  · by_cases h : 1 + v = 0
    · have he : v = -1 := by linarith
      rw [he]
      have hz : z + l * (-1) ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.2 hzl
      positivity
    · have h' : 0 < (1 + v) ^ 2 := sq_pos_of_ne_zero h
      positivity
  · by_cases h : 1 - v = 0
    · have he : v = 1 := by linarith
      rw [he]
      have hz : z - l * 1 ≠ 0 := by simpa using sub_ne_zero.2 hzl
      positivity
    · have h' : 0 < (1 - v) ^ 2 := sq_pos_of_ne_zero h
      positivity

private theorem log_product {k n l θ : ℝ} (hk : k < 1) (hn : 1 < n)
    (hl : l ^ 2 = 1 - n⁻¹) :
    let v := sqrt (n - k) * sineRatio k θ
    (cos θ - l * v) * (cos θ + l * v) = radicand (k / n) θ * ((1 + v) * (1 - v)) := by
  dsimp only
  have hn' : n ≠ 0 := by linarith
  have hg := Real.sq_sqrt (show 0 ≤ n - k by linarith)
  have hδ := (pos_delta hk θ).ne'
  have hd := sq_delta (θ := θ) hk
  have hz := Real.sin_sq_add_cos_sq θ
  simp only [sineRatio, radicand] at hd ⊢
  have h1 : (cos θ - l * (sqrt (n - k) * (sin θ / delta k θ))) *
      (cos θ + l * (sqrt (n - k) * (sin θ / delta k θ))) =
      cos θ ^ 2 - l ^ 2 * (sqrt (n - k)) ^ 2 * sin θ ^ 2 / delta k θ ^ 2 := by ring
  rw [h1, hl, hg]
  have h2 : (1 + sqrt (n - k) * (sin θ / delta k θ)) *
      (1 - sqrt (n - k) * (sin θ / delta k θ)) = 1 - (n - k) * sin θ ^ 2 / delta k θ ^ 2 := by
    calc
      _ = 1 - (sqrt (n - k)) ^ 2 * sin θ ^ 2 / delta k θ ^ 2 := by ring
      _ = _ := by rw [hg]
  rw [h2]
  field_simp [hδ, hn']
  linear_combination (n * cos θ ^ 2 - n + k * sin θ ^ 2) * hd +
    (n - n * k * sin θ ^ 2) * hz

private theorem poleLog_local {k n l θ : ℝ} (hk : k < 1) (hn : 1 < n)
    (hl : l ^ 2 = 1 - n⁻¹)
    (hA : 1 + sqrt (n - k) * sineRatio k θ ≠ 0)
    (hB : cos θ - l * (sqrt (n - k) * sineRatio k θ) ≠ 0) :
    poleLog k n l =ᶠ[𝓝 θ] fun φ =>
      let A := radicand (k / n) φ
      let L := sqrt (n - k) * sineRatio k φ
      (log A + 2 * log (1 + L) - 2 * log (cos φ - l * L)) / (2 * sqrt (n - k)) := by
  let L := fun φ => sqrt (n - k) * sineRatio k φ
  have hc : ContinuousAt L θ := ((sineRatio_deriv hk).const_mul _).continuousAt
  have h1 := (continuousAt_const.add hc).eventually_ne hA
  have h2 := (Real.continuous_cos.continuousAt.sub (continuousAt_const.mul hc)).eventually_ne hB
  filter_upwards [h1, h2] with φ h1 h2
  let A := radicand (k / n) φ
  let B := cos φ - l * L φ
  let C := cos φ + l * L φ
  let U := 1 + L φ
  let V := 1 - L φ
  have ha : 0 < A := pos_rad ((div_lt_one (by linarith)).2 (by linarith)) φ
  have hb : B ≠ 0 := h2
  have hu : U ≠ 0 := h1
  have hprod : B * C = A * (U * V) := log_product hk hn hl
  have hN : 0 < B ^ 2 + A * V ^ 2 := by positivity
  change log ((A * U ^ 2 + C ^ 2) / (B ^ 2 + A * V ^ 2)) / _ = _
  have he : (A * U ^ 2 + C ^ 2) / (B ^ 2 + A * V ^ 2) = A * U ^ 2 / B ^ 2 := by
    rw [div_eq_div_iff hN.ne' (pow_ne_zero _ hb)]
    linear_combination congrArg (· ^ 2) hprod
  rw [he, Real.log_div (mul_ne_zero ha.ne' (pow_ne_zero _ hu)) (pow_ne_zero _ hb),
    Real.log_mul ha.ne' (pow_ne_zero _ hu), Real.log_pow, Real.log_pow]
  norm_num
  rfl

private theorem poleLog_deriv_on_chart {k n l θ : ℝ} (hk : k < 1) (hn : 1 < n)
    (hl : l ^ 2 = 1 - n⁻¹) (hzl : cos θ ≠ l)
    (hA : 1 + sqrt (n - k) * sineRatio k θ ≠ 0)
    (hB : cos θ - l * (sqrt (n - k) * sineRatio k θ) ≠ 0) :
    HasDerivAt (poleLog k n l)
      ((1 / (cos θ - l) + l * k * sin θ ^ 2 / radicand (k / n) θ) / (n * delta k θ)) θ := by
  let g := sqrt (n - k)
  have hg : g ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hg2 : g ^ 2 = n - k := Real.sq_sqrt (by linarith)
  have hn0 : n ≠ 0 := by linarith
  have hR := (pos_rad (show k / n < 1 from (div_lt_one (by linarith)).2 (by linarith)) θ).ne'
  have hX := (((Real.hasDerivAt_sin θ).pow 2).const_mul (k / n)).const_sub 1
  have hL := (sineRatio_deriv hk (θ := θ)).const_mul g
  have hU := hL.const_add 1
  have hZ := (Real.hasDerivAt_cos θ).fun_sub (hL.const_mul l)
  refine (((((hX.log hR).fun_add ((hU.log hA).const_mul 2)).fun_sub
    ((hZ.log hB).const_mul 2)).div_const (2 * g)).congr_of_eventuallyEq
      (poleLog_local hk hn hl hA hB)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  change (-(k / n * (2 * sin θ * cos θ)) / radicand (k / n) θ +
    2 * ((g * (cos θ / delta k θ ^ 3)) / (1 + g * sineRatio k θ)) -
    2 * ((-sin θ - l * (g * (cos θ / delta k θ ^ 3))) /
      (cos θ - l * (g * sineRatio k θ)))) / (2 * g) = _
  have hδ := (pos_delta hk θ).ne'
  have hd := sq_delta (θ := θ) hk
  have hz := Real.sin_sq_add_cos_sq θ
  have hl' : n * l ^ 2 = n - 1 := by rw [hl]; field_simp
  generalize hS : sin θ = t at *
  generalize hZ' : cos θ = z at *
  generalize hD : delta k θ = D at *
  let A := n - k * t ^ 2
  let B := D + g * t
  let C := z * D - l * g * t
  have hnA : A ≠ 0 := by
    have hR' : radicand (k / n) θ = A / n := by unfold A radicand; rw [hS]; field_simp
    rw [hR'] at hR
    exact fun h => hR (by rw [h, zero_div])
  have hnB : B ≠ 0 := by
    have he : B = D * (1 + g * (t / D)) := by dsimp [B]; field_simp
    rw [he]
    exact mul_ne_zero hδ (by simpa only [sineRatio, hS, hD] using hA)
  have hnC : C ≠ 0 := by
    have he : C = D * (z - l * (g * (t / D))) := by dsimp [C]; field_simp
    rw [he]
    exact mul_ne_zero hδ (by simpa only [sineRatio, hS, hD] using hB)
  have hprod : (z * D + l * g * t) * C = (1 - n * t ^ 2) * (A / n) := by
    have h := log_product hk hn hl (θ := θ)
    simp only [sineRatio, hS, hZ', hD, radicand] at h
    change (z - l * (g * (t / D))) * (z + l * (g * (t / D))) =
      (1 - k / n * t ^ 2) * ((1 + g * (t / D)) * (1 - g * (t / D))) at h
    have e : D ^ 2 * ((1 + g * (t / D)) * (1 - g * (t / D))) = 1 - n * t ^ 2 := by
      field_simp [hδ]
      unfold radicand at hd
      rw [hS] at hd
      linear_combination hd - t ^ 2 * hg2
    rw [← e]
    have he : A / n = 1 - k / n * t ^ 2 := by dsimp [A]; field_simp
    rw [he]
    calc
      _ = D ^ 2 * ((z - l * (g * (t / D))) * (z + l * (g * (t / D)))) := by
        dsimp [C]; field_simp [hδ]
      _ = _ := by rw [h]; ring
  have htrue : n * (z ^ 2 - l ^ 2) = 1 - n * t ^ 2 := by
    linear_combination n * hz - hl'
  have hBprod : B * (D - g * t) = 1 - n * t ^ 2 := by
    unfold B
    unfold radicand at hd
    rw [hS] at hd
    linear_combination hd - t ^ 2 * hg2
  have hsimp : n * D ^ 2 - k * (1 - n * t ^ 2) = g ^ 2 := by
    unfold radicand at hd
    rw [hS] at hd
    linear_combination n * hd - hg2
  have hreduce : n * (z - l) * (g * z * (z + l) + t * D ^ 2 * B) =
      g * B * C + (z - l) * k * t * (1 - n * t ^ 2) * B := by
    calc
      _ = g * (n * (z ^ 2 - l ^ 2) * z + (z - l) * g * t * B) +
          (z - l) * k * t * (1 - n * t ^ 2) * B := by
            linear_combination (z - l) * t * B * hsimp
      _ = _ := by
        rw [htrue, ← hBprod]
        dsimp only [C]
        ring
  have heq : (g * z * (z + l) + t * D ^ 2 * B) / (B * C) =
      g / (n * (z - l)) + k * t * (z * D + l * g * t) / A := by
    have h₁ : k * t * (z * D + l * g * t) / A =
        k * t * (1 - n * t ^ 2) / (n * C) := by
      field_simp [hnA, hnC, hn0]
      have h : n * ((z * D + l * g * t) * C) = (1 - n * t ^ 2) * A := by rw [hprod]; field_simp
      linear_combination k * t * h
    rw [h₁]
    field_simp [hn0, sub_ne_zero.2 hzl, hnB, hnC]
    linear_combination hreduce
  have hRn : 1 - k / n * t ^ 2 = A / n := by dsimp [A]; field_simp
  have hBn : 1 + g * (t / D) = B / D := by dsimp [B]; field_simp
  have hCn : z - l * (g * (t / D)) = C / D := by dsimp [C]; field_simp
  simp only [radicand, sineRatio, hS, hD, hRn, hBn, hCn]
  calc
    _ = (-(k * t * z * D / A) + (g * z * (z + l) + t * D ^ 2 * B) / (B * C)) /
        (g * D) := by
      field_simp [hδ, hg, hnA, hnB, hnC, hn0]
      dsimp only [C]
      ring
    _ = _ := by
      rw [heq]
      field_simp [hδ, hg, hnA, hn0, sub_ne_zero.2 hzl]
      ring

private theorem sineRatio_neg (k θ : ℝ) : sineRatio k (-θ) = -sineRatio k θ := by
  simp [sineRatio, delta, radicand, Real.sin_neg, neg_div]

private theorem poleLog_neg (k n l θ : ℝ) : poleLog k n l (-θ) = -poleLog k n l θ := by
  simp only [poleLog, logArgument, radicand, sineRatio_neg, Real.cos_neg, Real.sin_neg, neg_sq, mul_neg,
    ← sub_eq_add_neg, sub_neg_eq_add]
  let A := (1 - k / n * sin θ ^ 2) * (1 + √(n - k) * sineRatio k θ) ^ 2 +
    (cos θ + l * (√(n - k) * sineRatio k θ)) ^ 2
  let B := (cos θ - l * (√(n - k) * sineRatio k θ)) ^ 2 +
    (1 - k / n * sin θ ^ 2) * (1 - √(n - k) * sineRatio k θ) ^ 2
  rw [show (1 - k / n * sin θ ^ 2) * (1 - √(n - k) * sineRatio k θ) ^ 2 +
    (cos θ - l * (√(n - k) * sineRatio k θ)) ^ 2 = B from add_comm _ _,
    show (cos θ + l * (√(n - k) * sineRatio k θ)) ^ 2 +
      (1 - k / n * sin θ ^ 2) * (1 + √(n - k) * sineRatio k θ) ^ 2 = A from add_comm _ _]
  change log (B / A) / _ = -(log (A / B) / _)
  rw [← inv_div A B, Real.log_inv, neg_div]

private theorem poleLog_deriv {k n l θ : ℝ} (hk : k < 1) (hn : 1 < n)
    (hl : l ^ 2 = 1 - n⁻¹) (hl0 : l ≠ 0) (hzl : cos θ ≠ l) :
    HasDerivAt (poleLog k n l)
      ((1 / (cos θ - l) + l * k * sin θ ^ 2 / radicand (k / n) θ) / (n * delta k θ)) θ := by
  let v := sqrt (n - k) * sineRatio k θ
  have ha := (pos_rad (show k / n < 1 from (div_lt_one (by linarith)).2 (by linarith)) θ).ne'
  have hprod : (cos θ - l * v) * (cos θ + l * v) = radicand (k / n) θ * ((1 + v) * (1 - v)) :=
    log_product hk hn hl
  by_cases hB : cos θ - l * v = 0
  · have hh : (1 + v) * (1 - v) = 0 := by
      rw [hB, zero_mul, eq_comm, mul_eq_zero] at hprod
      exact hprod.resolve_left ha
    have hv : v = -1 := by
      rcases mul_eq_zero.mp hh with h | h
      · linarith
      · have hv : v = 1 := by linarith
        rw [hv, mul_one] at hB
        exact (hzl (sub_eq_zero.mp hB)).elim
    have hz : cos θ = -l := by rw [hv] at hB; linarith
    have hA' : 1 + sqrt (n - k) * sineRatio k (-θ) ≠ 0 := by
      rw [sineRatio_neg, mul_neg]
      change 1 + -v ≠ 0
      rw [hv]; norm_num
    have hB' : cos (-θ) - l * (sqrt (n - k) * sineRatio k (-θ)) ≠ 0 := by
      rw [Real.cos_neg, sineRatio_neg, mul_neg]
      change cos θ - l * -v ≠ 0
      rw [hv, hz]
      intro h
      apply hl0
      linarith
    have hd := (poleLog_deriv_on_chart hk hn hl (by simpa only [Real.cos_neg] using hzl) hA' hB').comp θ
      (hasDerivAt_neg θ)
    have he : (fun y => -(poleLog k n l (-y))) = poleLog k n l := by
      funext y
      simp only [poleLog_neg, neg_neg]
    convert hd.neg using 1
    · exact he.symm
    · simp only [Real.sin_neg, Real.cos_neg, neg_sq, radicand, delta, mul_neg, mul_one, neg_neg]
  · have hA : 1 + v ≠ 0 := by
      intro h
      rw [h, zero_mul, mul_zero] at hprod
      have hz := sub_eq_zero.mp (show cos θ + l * v - 0 = 0 from by
        rw [sub_zero]; exact (mul_eq_zero.mp hprod).resolve_left hB)
      have hv : v = -1 := by linarith
      rw [hv, mul_neg_one, ← sub_eq_add_neg] at hz
      exact hzl (by linarith)
    exact poleLog_deriv_on_chart hk hn hl hzl hA hB

def positive (k s θ : ℝ) : ℝ :=
  let b := 1 + s
  let a := 1 - s
  let n := characteristic s
  let l := a / b
  (-realEllipticF θ k) / b +
    2 * (a * (realEllipticF θ k - realEllipticPi (k / n) θ k) + b * poleLog k n l θ) /
      (b * (-4 * s))

theorem positive_deriv {k s θ : ℝ} (hK : k < 1) (hs : 0 < s) (hs₁ : s ≠ 1)
    (hpole : 1 - s - (1 + s) * cos θ ≠ 0) : HasDerivAt (positive k s) (kernel k s θ) θ := by
  let n := characteristic s
  let l := (1 - s) / (1 + s)
  have hb : 1 + s ≠ 0 := by linarith
  have ha : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs₁)
  have hl0 : l ≠ 0 := div_ne_zero ha hb
  have hn : 1 < n := by
    have h : 0 < (1 - s) ^ 2 := sq_pos_of_ne_zero ha
    exact (lt_div_iff₀ (show 0 < 4 * s by positivity)).2 (by nlinarith)
  have hn0 : n ≠ 0 := by linarith
  have hl : l ^ 2 = 1 - n⁻¹ := by
    dsimp [l, n, characteristic]
    field_simp [hb, hs.ne']
    ring
  have hcos : cos θ ≠ l := by
    intro h
    apply hpole
    rw [h]
    dsimp [l]
    field_simp [hb]
    ring
  have hR := (pos_rad (show k / n < 1 from (div_lt_one (by linarith)).2 (by linarith)) θ).ne'
  have hδ := (pos_delta hK θ).ne'
  have hF := hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hK θ)
  have hP := hasDerivAt_realEllipticPi (n := k / n) ⟨realEllipticDomain_of_lt_one hK θ,
    hR, by intro h; have hh : k / n < 1 := (div_lt_one (by linarith)).2 (by linarith); linarith⟩
  have hL := poleLog_deriv hK hn hl hl0 hcos
  refine ((hF.neg.div_const (1 + s)).fun_add
    ((((hF.fun_sub hP).const_mul (1 - s)).fun_add (hL.const_mul (1 + s))).const_mul 2 |>.div_const
      ((1 + s) * (-4 * s)))).congr_deriv ?_
  change -(delta k θ)⁻¹ / (1 + s) +
    2 * ((1 - s) * ((delta k θ)⁻¹ - (radicand (k / n) θ * delta k θ)⁻¹) +
      (1 + s) * ((1 / (cos θ - l) + l * k * sin θ ^ 2 / radicand (k / n) θ) / (n * delta k θ))) /
        ((1 + s) * (-4 * s)) = _
  have hsplit : (1 - s) * ((delta k θ)⁻¹ - (radicand (k / n) θ * delta k θ)⁻¹) +
      (1 + s) * ((1 / (cos θ - l) + l * k * sin θ ^ 2 / radicand (k / n) θ) / (n * delta k θ)) =
      (1 + s) / (n * (cos θ - l) * delta k θ) := by
    have hR' : n - k * sin θ ^ 2 ≠ 0 := by
      convert mul_ne_zero hn0 hR using 1
      dsimp [radicand]
      field_simp
    unfold radicand
    field_simp [hn0, hδ, hR, hR', sub_ne_zero.2 hcos]
    dsimp only [l]
    field_simp [hb]
    ring
  rw [hsplit]
  have hzl : (1 + s) * (cos θ - l) = -(1 - s - (1 + s) * cos θ) := by
    dsimp only [l]
    field_simp [hb]
    ring
  have hZ : cos θ - l = -(1 - s - (1 + s) * cos θ) / (1 + s) := by
    apply (eq_div_iff hb).2
    rw [mul_comm]
    exact hzl
  unfold kernel
  rw [hZ]
  dsimp only [n, characteristic]
  field_simp [hb, hδ, hs.ne', hpole]
  ring

def first (k θ : ℝ) : ℝ := realEllipticF θ k

def second (k θ : ℝ) : ℝ :=
  2 * sin θ * delta k θ / (1 + cos θ) + realEllipticF θ k - 2 * realEllipticE θ k

theorem first_deriv {k θ : ℝ} (hk : k < 1) :
    HasDerivAt (first k) (delta k θ)⁻¹ θ :=
  hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hk θ)

theorem second_deriv {k θ : ℝ} (hk : k < 1) (hz : 1 + cos θ ≠ 0) :
    HasDerivAt (second k) ((1 - cos θ) / ((1 + cos θ) * delta k θ)) θ := by
  have hD := delta_deriv (θ := θ) hk
  have hF := first_deriv (θ := θ) hk
  have hE := hasDerivAt_realEllipticE θ k
  have h1 := ((((Real.hasDerivAt_sin θ).const_mul 2).fun_mul hD).fun_div
    ((Real.hasDerivAt_cos θ).const_add 1) hz)
  refine ((h1.fun_add hF).fun_sub (hE.const_mul 2)).congr_deriv ?_
  change ((2 * cos θ * delta k θ + 2 * sin θ * (-k * sin θ * cos θ / delta k θ)) *
    (1 + cos θ) - 2 * sin θ * delta k θ * -sin θ) / (1 + cos θ) ^ 2 +
        (delta k θ)⁻¹ - 2 * delta k θ = _
  have h := Real.sin_sq_add_cos_sq θ
  have hs := sq_delta (θ := θ) hk
  unfold radicand at hs
  field_simp [(pos_delta hk θ).ne', hz]
  linear_combination 2 * delta k θ ^ 2 * h - 2 * cos θ * (1 + cos θ) * hs

def amplitude (w : ℝ) : ℝ := 2 * arctan w

def radical (k w : ℝ) : ℝ := sqrt ((1 + w ^ 2) ^ 2 - 4 * k * w ^ 2)

theorem amplitude_deriv (w : ℝ) : HasDerivAt amplitude (2 / (1 + w ^ 2)) w := by
  unfold amplitude
  simpa only [div_eq_mul_inv, one_mul] using (Real.hasDerivAt_arctan w).const_mul 2

theorem sin_amplitude (w : ℝ) : sin (amplitude w) = 2 * w / (1 + w ^ 2) := by
  have h : 0 < 1 + w ^ 2 := by positivity
  have hs : 0 < sqrt (1 + w ^ 2) := Real.sqrt_pos.2 h
  rw [amplitude, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp [h.ne', hs.ne']
  rw [Real.sq_sqrt h.le]

theorem cos_amplitude (w : ℝ) : cos (amplitude w) = (1 - w ^ 2) / (1 + w ^ 2) := by
  have h : 0 < 1 + w ^ 2 := by positivity
  have hs : 0 < sqrt (1 + w ^ 2) := Real.sqrt_pos.2 h
  rw [amplitude, Real.cos_two_mul, Real.cos_arctan]
  field_simp [h.ne', hs.ne']
  rw [Real.sq_sqrt h.le]
  ring

theorem radical_eq (k w : ℝ) : radical k w = (1 + w ^ 2) * delta k (amplitude w) := by
  have h : 0 < 1 + w ^ 2 := by positivity
  unfold radical delta radicand
  rw [sin_amplitude]
  calc
    _ = sqrt ((1 + w ^ 2) ^ 2 * (1 - k * (2 * w / (1 + w ^ 2)) ^ 2)) := by
      congr 1
      field_simp [h.ne']
      ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]

theorem cos_amplitude_ne_neg_one (w : ℝ) : 1 + cos (amplitude w) ≠ 0 := by
  have h : 0 < 1 + w ^ 2 := by positivity
  rw [cos_amplitude, add_div_eq_mul_add_div _ _ h.ne']
  apply div_ne_zero _ h.ne'
  linarith

theorem amplitude_first {k w : ℝ} (hk : k < 1) :
    HasDerivAt (first k ∘ amplitude) (2 / radical k w) w := by
  have h := (first_deriv (θ := amplitude w) hk).comp w (amplitude_deriv w)
  refine h.congr_deriv ?_
  rw [radical_eq]
  field_simp

theorem amplitude_second {k w : ℝ} (hk : k < 1) :
    HasDerivAt (second k ∘ amplitude) (2 * w ^ 2 / radical k w) w := by
  have h := (second_deriv hk (cos_amplitude_ne_neg_one w)).comp w (amplitude_deriv w)
  refine h.congr_deriv ?_
  have h₁ : (1 + w ^ 2 : ℝ) ≠ 0 := (show 0 < (1 + w ^ 2 : ℝ) by positivity).ne'
  have h₂ := (pos_delta hk (amplitude w)).ne'
  rw [radical_eq, cos_amplitude]
  field_simp [h₁, h₂]
  ring

private theorem amplitude_third {A : ℝ → ℝ} {k s w : ℝ} (hk : k < 1) (hs : w ^ 2 ≠ s)
    (h : HasDerivAt A (kernel k s (amplitude w)) (amplitude w)) :
    HasDerivAt (A ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w := by
  refine (h.comp w (amplitude_deriv w)).congr_deriv ?_
  have h₁ : (1 + w ^ 2 : ℝ) ≠ 0 := (show 0 < (1 + w ^ 2 : ℝ) by positivity).ne'
  have h₂ := (pos_delta hk (amplitude w)).ne'
  have h₃ : 1 - s - (1 + s) * cos (amplitude w) = 2 * (w ^ 2 - s) / (1 + w ^ 2) := by
    rw [cos_amplitude]; field_simp [h₁]; ring
  unfold kernel
  rw [radical_eq, h₃, cos_amplitude]
  field_simp [h₁, h₂, sub_ne_zero.2 hs]
  ring

theorem amplitude_minusOne {k w : ℝ} (hk : 0 < k) (hK : k < 1) :
    HasDerivAt (minusOne k ∘ amplitude) (2 / ((w ^ 2 - (-1)) * radical k w)) w :=
  amplitude_third hK (by nlinarith [sq_nonneg w]) (minusOne_deriv hk hK)

theorem amplitude_plusOne {k w : ℝ} (hK : k < 1) (hs : w ^ 2 ≠ 1) :
    HasDerivAt (plusOne k ∘ amplitude) (2 / ((w ^ 2 - 1) * radical k w)) w :=
  amplitude_third hK hs (plusOne_deriv hK (by
    rw [cos_amplitude]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm hs)) (by positivity)))

theorem amplitude_negative {k s w : ℝ} (hk : characteristic s < k) (hK : k < 1) (hs : s < 0) (hs₁ : s ≠ -1) :
    HasDerivAt (negative k s ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w :=
  amplitude_third hK (by nlinarith [sq_nonneg w]) (negative_deriv hk hK hs hs₁)

theorem amplitude_positive {k s w : ℝ} (hK : k < 1) (hs : 0 < s) (hs₁ : s ≠ 1) (hw : w ^ 2 ≠ s) :
    HasDerivAt (positive k s ∘ amplitude) (2 / ((w ^ 2 - s) * radical k w)) w := by
  apply amplitude_third hK hw (positive_deriv hK hs hs₁ ?_)
  have h : 1 - s - (1 + s) * cos (amplitude w) = 2 * (w ^ 2 - s) / (1 + w ^ 2) := by
    rw [cos_amplitude]; field_simp; ring
  rw [h]
  exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 hw)) (by positivity)

end

end OSR.RubiExtension.Trinomials.CubicLegendre
