module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubicBinomialSquareRoot
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.ThreeHalves

/-!
# Antiderivatives of `x / ((a + b x³) √(c + d x³))` over ℂ

For `a d = 4 b c`, and for `b² c² - 20 a b c d - 8 a² d² = 0` with the two binomials exchanged. The four printed inverse tangents off
their branch cuts, and the proof that the listed expressions vary near every point. The letter `ε` is `1` where the radicand's constant
term is positive and `-1` where it is negative, and `F` and `G` are the two inverse tangents with slopes `(1 ± ε u²)⁻¹`.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `cubic_square_root_twenty_squares` for `p² = r`. -/
theorem complex_cubic_square_root_twenty_squares {ε p q r y w : ℂ} (hε : ε ^ 2 = 1) (hp : p ^ 2 = r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2) (hw2 : w ^ 2 = ε * (1 + y ^ 3)) :
    1 + ε * ((1 - r) * w * (q * p ^ 3)⁻¹) ^ 2 = (2 * r - 3) * 9⁻¹ * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r))) ∧
      (q * w) ^ 2 + ε * (p * (1 + r) * (1 + y)) ^ 2 = 2 * ε * ((1 + y) * (y + 1 + r) ^ 2) ∧
      (q * w) ^ 2 + -ε * ((1 - r) * p * (1 + y)) ^ 2 = 2 * ε * ((1 + y) * (y + 1 - r) ^ 2) ∧
      (q * w) ^ 2 + -ε * (p * (1 + r - 2 * y)) ^ 2 = 2 * ε * ((y + 1 - r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r))) := by
  simpa only [mul_one] using cubic_square_root_twenty_squares (σ := 1) hε (one_pow 2) (by rw [hp, one_mul]) hr hq hw2

/-- The principal square root of a cubic binomial that is off the cut. -/
theorem complex_sqrt_of_cubic_binomial {c d v : ℂ} (hv : c + d * v ^ 3 ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt (c + d * v ^ 3) ≠ 0 ∧ ∃ W', HasDerivAt (fun v => ComplexFunctions.sqrt (c + d * v ^ 3)) W' v ∧
      2 * ComplexFunctions.sqrt (c + d * v ^ 3) * W' = 3 * d * v ^ 2 := by
  have h0 := Complex.slitPlane_ne_zero hv
  have w0 : ComplexFunctions.sqrt (c + d * v ^ 3) ≠ 0 := fun h => h0 ((complex_sqrt_eq_zero _).1 h)
  have hU : HasDerivAt (fun v : ℂ => c + d * v ^ 3) (d * (3 * v ^ 2)) v := by
    simpa using (((hasDerivAt_id' v).fun_pow 3).const_mul d).const_add c
  have h2 := complex_sqrt_sq (c + d * v ^ 3)
  simp only [ComplexFunctions.sqrt] at h2 w0 ⊢
  refine ⟨w0, _, hU.cpow_const hv, ?_⟩
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  generalize (c + d * v ^ 3) ^ (_ : ℂ) = w at *
  rw [← h2]
  field_simp

/-- The square root `W` over a square root `s` of `ε c`, for `c + d x³ = c (1 + (κ x)³)`. -/
theorem complex_sqrt_of_cubic_binomial_normalized {ε κ c d s v : ℂ} (hε : ε ^ 2 = 1) (hs : s ^ 2 = ε * c) (hκ : κ ^ 3 * c = d) (c0 : c ≠ 0)
    (hv : c + d * v ^ 3 ∈ Complex.slitPlane) :
    s ≠ 0 ∧ 1 + (κ * v) ^ 3 ≠ 0 ∧ ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹ ≠ 0 ∧
      (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹) ^ 2 = ε * (1 + (κ * v) ^ 3) ∧
      ∃ w', HasDerivAt (fun v => ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹) w' v ∧
        2 * (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹) * w' = 3 * ε * κ ^ 3 * v ^ 2 := by
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have s0 : s ≠ 0 := fun h => mul_ne_zero ε0 c0 (by rw [← hs, h]; ring)
  obtain ⟨w0, W', hW, hW'⟩ := complex_sqrt_of_cubic_binomial hv
  have h0 := Complex.slitPlane_ne_zero hv
  have e : c + d * v ^ 3 = c * (1 + (κ * v) ^ 3) := by rw [← hκ]; ring
  have h2 := complex_sqrt_sq (c + d * v ^ 3)
  refine ⟨s0, right_ne_zero_of_mul (e ▸ h0), mul_ne_zero w0 (inv_ne_zero s0), ?_, _, hW.mul_const s⁻¹, ?_⟩
  · rw [mul_pow, inv_pow, h2, hs, e]
    field_simp
    linear_combination -(1 + (κ * v) ^ 3) * hε
  · have : 2 * (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹) * (W' * s⁻¹) = (2 * ComplexFunctions.sqrt (c + d * v ^ 3) * W') * (s ^ 2)⁻¹ := by
      ring
    rw [this, hW', hs, ← hκ]
    field_simp
    linear_combination -(κ ^ 3 * v ^ 2) * hε

/-- `hasDerivAt_cubic_square_root_four` with the printed arguments. -/
theorem hasDerivAt_principal_cubic_square_root_four {F G : ℂ → ℂ} {ε β κ r s a b c d t : ℂ}
    (hF : ∀ u, 1 + ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt G (1 + -ε * u ^ 2)⁻¹ u) (hε : ε ^ 2 = 1) (hβ : β ^ 3 = 2) (hr : r ^ 2 = 3)
    (hs : s ^ 2 = ε * c) (hκ : κ ^ 3 * c = d) (b0 : b ≠ 0) (c0 : c ≠ 0) (ha : 4 * b * c = a * d) (ht : c + d * t ^ 3 ∈ Complex.slitPlane)
    (h1 : 1 + -ε * (ComplexFunctions.sqrt (c + d * t ^ 3) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : 1 + ε * (ComplexFunctions.sqrt (c + d * t ^ 3) * (r * s)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : 1 + ε * (r * s * (1 + β * κ * t) * (ComplexFunctions.sqrt (c + d * t ^ 3))⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h4 : 1 + -ε * (s * (1 + -1 * β * κ * t) * (ComplexFunctions.sqrt (c + d * t ^ 3))⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => ε * (κ * G (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹) * (9 * β ^ 2 * b * s)⁻¹) +
        ε * (κ * F (ComplexFunctions.sqrt (c + d * v ^ 3) * (r * s)⁻¹) * (3 * β ^ 2 * r * b * s)⁻¹) -
        κ * F (r * s * (1 + β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹) * (3 * β ^ 2 * r * b * s)⁻¹ -
        κ * G (s * (1 + -1 * β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹) * (3 * β ^ 2 * b * s)⁻¹)
      (t * ((a + b * t ^ 3) * ComplexFunctions.sqrt (c + d * t ^ 3))⁻¹) t := by
  obtain ⟨s0, -, w0, hw2, w', hw, hw'⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ c0 ht
  have a2 (v : ℂ) : ComplexFunctions.sqrt (c + d * v ^ 3) * (r * s)⁻¹ = ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹ * r⁻¹ := by rw [mul_inv]; ring
  have a3 (v : ℂ) : r * s * (1 + β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹ = r * (1 + β * (κ * v)) * (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹)⁻¹ := by
    rw [mul_inv, inv_inv]; ring
  have a4 (v : ℂ) : s * (1 + -1 * β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹ = (1 - β * (κ * v)) * (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹)⁻¹ := by
    rw [mul_inv, inv_inv]; ring
  simp only [a2, a3, a4] at h2 h3 h4 ⊢
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have β0 : β ≠ 0 := fun h => by norm_num [h] at hβ
  have J := Complex.slitPlane_ne_zero h2
  rw [(cubic_square_root_four_squares hε hβ hr hw2).2.1] at J
  have D := (hasDerivAt_cubic_square_root_four Complex.zero_notMem_slitPlane hF hG hε hβ hr hw hw2 hw' w0 h1 h2 h3 h4).const_mul (κ * (9 * β ^ 2 * b * s)⁻¹)
  refine (D.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have W0 := left_ne_zero_of_mul w0
    have J' := left_ne_zero_of_mul J
    have e : κ ^ 3 * (a + b * t ^ 3) = b * (4 + (κ * t) ^ 3) := by
      refine mul_right_cancel₀ c0 ?_
      linear_combination (a + b * t ^ 3 - b * t ^ 3) * hκ - ha
    have A0 : a + b * t ^ 3 ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero b0 J')
    generalize ComplexFunctions.sqrt (c + d * t ^ 3) = W at *
    generalize 4 + (κ * t) ^ 3 = J at *
    generalize a + b * t ^ 3 = A at *
    field_simp
    linear_combination t * e
  · have i : (3 * β ^ 2 * r * b * s)⁻¹ = r * (9 * β ^ 2 * b * s)⁻¹ := by
      field_simp
      linear_combination -3 * hr
    dsimp only
    rw [i]
    ring

/-- `hasDerivAt_cubic_square_root_twenty` with the printed arguments, for `r = (b c - 10 a d)/(6 a d)`. -/
theorem hasDerivAt_principal_cubic_square_root_twenty {F G : ℂ → ℂ} {ε κ p q r s a b c d t : ℂ}
    (hF : ∀ u, 1 + ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt G (1 + -ε * u ^ 2)⁻¹ u) (hε : ε ^ 2 = 1) (hp : p ^ 2 = r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2)
    (hs : s ^ 2 = ε * a) (hκ : κ ^ 3 * a = b) (a0 : a ≠ 0) (d0 : d ≠ 0) (hc : b * c = (10 + 6 * r) * (a * d)) (ht : a + b * t ^ 3 ∈ Complex.slitPlane)
    (h1 : 1 + ε * ((1 + -1 * r) * ComplexFunctions.sqrt (a + b * t ^ 3) * (q * s * p ^ 3)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : 1 + ε * (s * p * (1 + r) * (1 + κ * t) * (q * ComplexFunctions.sqrt (a + b * t ^ 3))⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : 1 + -ε * (s * (1 + -1 * r) * p * (1 + κ * t) * (q * ComplexFunctions.sqrt (a + b * t ^ 3))⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h4 : 1 + -ε * (s * p * (1 + r + -2 * κ * t) * (q * ComplexFunctions.sqrt (a + b * t ^ 3))⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -(ε * (κ * (2 + -1 * r) * F ((1 + -1 * r) * ComplexFunctions.sqrt (a + b * v ^ 3) * (q * s * p ^ 3)⁻¹) * (3 * q * s * d * p ^ 3)⁻¹)) -
        κ * (2 + -1 * r) * F (s * p * (1 + r) * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹) * (2 * q * s * d * p ^ 3)⁻¹ -
        κ * (2 + -1 * r) * G (s * (1 + -1 * r) * p * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹) * (6 * q * s * d * p)⁻¹ -
        κ * (2 + -1 * r) * G (s * p * (1 + r + -2 * κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹) * (3 * q * s * d * p)⁻¹)
      (t * ((c + d * t ^ 3) * ComplexFunctions.sqrt (a + b * t ^ 3))⁻¹) t := by
  obtain ⟨s0, -, w0, hw2, w', hw, hw'⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 ht
  have a1 (v : ℂ) : (1 + -1 * r) * ComplexFunctions.sqrt (a + b * v ^ 3) * (q * s * p ^ 3)⁻¹ = (1 - r) * (ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹) * (q * p ^ 3)⁻¹ := by
    simp only [mul_inv]; ring
  have a2 (v : ℂ) : s * p * (1 + r) * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹ =
      p * (1 + r) * (1 + κ * v) * (q * (ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹))⁻¹ := by simp only [mul_inv, inv_inv]; ring
  have a3 (v : ℂ) : s * (1 + -1 * r) * p * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹ =
      (1 - r) * p * (1 + κ * v) * (q * (ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹))⁻¹ := by simp only [mul_inv, inv_inv]; ring
  have a4 (v : ℂ) : s * p * (1 + r + -2 * κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹ =
      p * (1 + r - 2 * (κ * v)) * (q * (ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹))⁻¹ := by simp only [mul_inv, inv_inv]; ring
  simp only [a1, a2, a3, a4] at h1 h2 h3 h4 ⊢
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have q0 : q ≠ 0 := fun h => by norm_num [h] at hq
  have J := Complex.slitPlane_ne_zero h1
  have f : (κ * t) ^ 3 + (1 + r) ^ 3 = (κ * t + 1 + r) * ((κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r)) := by linear_combination (κ * t + 1 + r) * hr
  rw [(complex_cubic_square_root_twenty_squares hε hp hr hq hw2).1, ← f] at J
  have D0 := hasDerivAt_cubic_square_root_twenty (U := Complex.slitPlane) (σ := 1) (F := F) (G := G) Complex.zero_notMem_slitPlane (by simpa only [mul_one] using hF)
    (by simpa only [mul_one] using hG) hε (one_pow 2) (by rw [hp, one_mul]) hr hq hw hw2 hw' w0 (by simpa only [mul_one] using h1)
    (by simpa only [mul_one] using h2) (by simpa only [mul_one] using h3) (by simpa only [mul_one] using h4)
  simp only [mul_one, one_mul] at D0
  have D := D0.const_mul (-(κ * (2 - r) * (q * s * d)⁻¹))
  refine (D.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have W0 := left_ne_zero_of_mul w0
    have J' := right_ne_zero_of_mul J
    have e : κ ^ 3 * (c + d * t ^ 3) = d * ((κ * t) ^ 3 + (1 + r) ^ 3) := by
      refine mul_right_cancel₀ a0 ?_
      linear_combination c * hκ + hc - a * d * (r + 3) * hr
    have A0 : c + d * t ^ 3 ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero d0 J')
    generalize ComplexFunctions.sqrt (a + b * t ^ 3) = W at *
    generalize (κ * t) ^ 3 + (1 + r) ^ 3 = J at *
    generalize c + d * t ^ 3 = A at *
    field_simp
    linear_combination t * e - κ ^ 3 * t * A * hr
  · dsimp only
    simp only [mul_inv]
    ring

/-- The listed expressions of the rules with `a d = 4 b c` vary. -/
theorem cubic_square_root_four_varies {ε β κ r s c d t : ℂ} (hε : ε ^ 2 = 1) (hβ : β ^ 3 = 2) (hr : r ^ 2 = 3)
    (hs : s ^ 2 = ε * c) (hκ : κ ^ 3 * c = d) (c0 : c ≠ 0) (κ0 : κ ≠ 0) (ht : ∀ᶠ v in 𝓝 t, c + d * v ^ 3 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + -ε * (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + ε * (ComplexFunctions.sqrt (c + d * v ^ 3) * (r * s)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + ε * (r * s * (1 + β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -ε * (s * (1 + -1 * β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹) ^ 2) := by
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have β0 : β ≠ 0 := fun h => by norm_num [h] at hβ
  have hS : HasNonzeroDerivativeNear t (fun v => κ * v) := ⟨fun _ => κ, .of_forall fun v => ⟨by simpa using (hasDerivAt_id' v).const_mul κ, κ0⟩⟩
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => κ * v) v := .of_forall fun v => by fun_prop
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P3 := hS.eventually_eval_ne_zero hd ((.X + .C (β ^ 2)) ^ 2 * (1 - .C (β ^ 2) * .X ^ 2)) 0 (by simp [β0])
  have P4 := hS.eventually_eval_ne_zero hd (.C (β ^ 2) * .X ^ 4 - .C (4 * β) * .X ^ 3 + 3 * .X ^ 2 - .C (2 * β ^ 2) * .X + .C (2 * β)) 0 (by simp [β0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_ofNat] at P1 P3 P4
  have d3 (z : ℂ) : HasDerivAt (fun z : ℂ => z ^ 3) (3 * z ^ 2) z := by simpa using (hasDerivAt_id' z).fun_pow 3
  have hn := (nhdsWithin_le_nhds (s := {t}ᶜ) ht)
  refine ⟨hS.of_eventually_comp (g := fun z => -z ^ 3) (g' := fun z => -(3 * z ^ 2)) ?_ ?_,
    hS.of_eventually_comp (g := fun z => (4 + z ^ 3) * 3⁻¹) (g' := fun z => 3 * z ^ 2 * 3⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => (z + β ^ 2) ^ 3 * (1 + z ^ 3)⁻¹) (g' := fun z => 3 * ((z + β ^ 2) ^ 2 * (1 - β ^ 2 * z ^ 2)) * ((1 + z ^ 3) ^ 2)⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => z * (z ^ 2 - β ^ 2 * z + 2 * β) * (1 + z ^ 3)⁻¹)
      (g' := fun z => (β ^ 2 * z ^ 4 - 4 * β * z ^ 3 + 3 * z ^ 2 - 2 * β ^ 2 * z + 2 * β) * ((1 + z ^ 3) ^ 2)⁻¹) ?_ ?_⟩
  · filter_upwards [P1] with v h
    exact ⟨(d3 _).fun_neg, neg_ne_zero.2 (mul_ne_zero three_ne_zero (pow_ne_zero 2 h))⟩
  · filter_upwards [hn] with v hv
    obtain ⟨-, -, -, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ c0 hv
    exact (cubic_square_root_four_squares hε hβ hr hw2).1
  · filter_upwards [P1] with v h
    exact ⟨((d3 _).const_add 4).mul_const 3⁻¹, mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 h)) (inv_ne_zero three_ne_zero)⟩
  · filter_upwards [hn] with v hv
    obtain ⟨-, -, -, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ c0 hv
    rw [← (cubic_square_root_four_squares hε hβ hr hw2).2.1]
    simp only [mul_inv]; ring
  · filter_upwards [hn, P3] with v hv h
    obtain ⟨-, y0, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ c0 hv
    refine ⟨((((hasDerivAt_id' _).add_const (β ^ 2)).fun_pow 3).fun_mul (((d3 _).const_add 1).fun_inv y0)).congr_deriv ?_,
      mul_ne_zero (mul_ne_zero three_ne_zero h) (inv_ne_zero (pow_ne_zero 2 y0))⟩
    push_cast
    field_simp
    ring
  · filter_upwards [hn] with v hv
    obtain ⟨s0, y0, w0, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ c0 hv
    have f := (cubic_square_root_four_squares hε hβ hr hw2).2.2.1
    have a3 : r * s * (1 + β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹ = r * (1 + β * (κ * v)) * (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv]; ring
    rw [a3]
    generalize ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹ = w at *
    generalize κ * v = y at *
    have e : 1 + ε * (r * (1 + β * y) * w⁻¹) ^ 2 = (w ^ 2 + ε * (r * (1 + β * y)) ^ 2) * (w ^ 2)⁻¹ := by field_simp
    rw [e, f, hw2]
    field_simp
  · filter_upwards [hn, P4] with v hv h
    obtain ⟨-, y0, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ c0 hv
    refine ⟨(((hasDerivAt_id' _).fun_mul ((((hasDerivAt_id' _).fun_pow 2).fun_sub ((hasDerivAt_id' _).const_mul (β ^ 2))).add_const (2 * β))).fun_mul
      (((d3 _).const_add 1).fun_inv y0)).congr_deriv ?_, mul_ne_zero h (inv_ne_zero (pow_ne_zero 2 y0))⟩
    push_cast
    field_simp
    ring
  · filter_upwards [hn] with v hv
    obtain ⟨s0, y0, w0, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ c0 hv
    have f := (cubic_square_root_four_squares hε hβ hr hw2).2.2.2
    have a4 : s * (1 + -1 * β * κ * v) * (ComplexFunctions.sqrt (c + d * v ^ 3))⁻¹ = (1 - β * (κ * v)) * (ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv]; ring
    rw [a4]
    generalize ComplexFunctions.sqrt (c + d * v ^ 3) * s⁻¹ = w at *
    generalize κ * v = y at *
    have e : 1 + -ε * ((1 - β * y) * w⁻¹) ^ 2 = (w ^ 2 + -ε * (1 - β * y) ^ 2) * (w ^ 2)⁻¹ := by field_simp
    rw [e, f, hw2]
    field_simp

/-- The listed expressions of the rules with `b² c² - 20 a b c d - 8 a² d² = 0` vary. -/
theorem cubic_square_root_twenty_varies {ε κ p q r s a b t : ℂ} (hε : ε ^ 2 = 1) (hp : p ^ 2 = r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2)
    (hs : s ^ 2 = ε * a) (hκ : κ ^ 3 * a = b) (a0 : a ≠ 0) (κ0 : κ ≠ 0) (ht : ∀ᶠ v in 𝓝 t, a + b * v ^ 3 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + ε * ((1 + -1 * r) * ComplexFunctions.sqrt (a + b * v ^ 3) * (q * s * p ^ 3)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + ε * (s * p * (1 + r) * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -ε * (s * (1 + -1 * r) * p * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -ε * (s * p * (1 + r + -2 * κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹) ^ 2) := by
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have q0 : q ≠ 0 := fun h => by norm_num [h] at hq
  have R (n : ℂ) (h : n ^ 2 ≠ 3) : n + r ≠ 0 ∧ n - r ≠ 0 :=
    ⟨fun e => h (by rw [← hr, eq_neg_of_add_eq_zero_left e]; ring), fun e => h (by rw [← hr, sub_eq_zero.1 e])⟩
  obtain ⟨r1, r2⟩ := R 1 (by norm_num)
  obtain ⟨r3, r4⟩ := R 3 (by norm_num)
  have r5 : 2 * r - 3 ≠ 0 := fun h => by
    have : (2 * r) ^ 2 = 9 := by rw [sub_eq_zero.1 h]; norm_num
    rw [mul_pow, hr] at this
    norm_num at this
  have hS : HasNonzeroDerivativeNear t (fun v => κ * v) := ⟨fun _ => κ, .of_forall fun v => ⟨by simpa using (hasDerivAt_id' v).const_mul κ, κ0⟩⟩
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => κ * v) v := .of_forall fun v => by fun_prop
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P2 := hS.eventually_eval_ne_zero hd ((.X + .C (1 + r)) * (.C (3 + r) - .C (3 + 2 * r) * .X)) 0 (by simp [r1, r3])
  have P3 := hS.eventually_eval_ne_zero hd ((.X + .C (1 - r)) * (.C (3 - r) - .C (3 - 2 * r) * .X)) 0 (by simp [r2, r4])
  have P4 := hS.eventually_eval_ne_zero hd ((.C (1 + r) - 2 * .X) * (4 + .C (3 * (1 + r)) * .X ^ 2 - 2 * .X ^ 3)) 0 (by simp [r1])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_ofNat] at P1 P2 P3 P4
  have d3 (z : ℂ) : HasDerivAt (fun z : ℂ => z ^ 3) (3 * z ^ 2) z := by simpa using (hasDerivAt_id' z).fun_pow 3
  have dQ (z : ℂ) : HasDerivAt (fun z : ℂ => 1 - z + z ^ 2) (-1 + 2 * z) z := by simpa using ((hasDerivAt_id' z).const_sub 1).fun_add ((hasDerivAt_id' z).fun_pow 2)
  have dL (c z : ℂ) : HasDerivAt (fun z : ℂ => (z + c) ^ 2) (2 * (z + c)) z := by simpa using ((hasDerivAt_id' z).add_const c).fun_pow 2
  have hn := (nhdsWithin_le_nhds (s := {t}ᶜ) ht)
  have fy (y : ℂ) : 1 + y ^ 3 = (1 + y) * (1 - y + y ^ 2) := by ring
  refine ⟨hS.of_eventually_comp (g := fun z => (2 * r - 3) * 9⁻¹ * (z ^ 3 + (1 + r) ^ 3)) (g' := fun z => (2 * r - 3) * 9⁻¹ * (3 * z ^ 2)) ?_ ?_,
    hS.of_eventually_comp (g := fun z => (z + (1 + r)) ^ 2 * (1 - z + z ^ 2)⁻¹)
      (g' := fun z => (z + (1 + r)) * (3 + r - (3 + 2 * r) * z) * ((1 - z + z ^ 2) ^ 2)⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => (z + (1 - r)) ^ 2 * (1 - z + z ^ 2)⁻¹)
      (g' := fun z => (z + (1 - r)) * (3 - r - (3 - 2 * r) * z) * ((1 - z + z ^ 2) ^ 2)⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => 1 - r * 2⁻¹ * ((1 + r - 2 * z) ^ 2 * (1 + z ^ 3)⁻¹))
      (g' := fun z => r * 2⁻¹ * ((1 + r - 2 * z) * (4 + 3 * (1 + r) * z ^ 2 - 2 * z ^ 3)) * ((1 + z ^ 3) ^ 2)⁻¹) ?_ ?_⟩
  · filter_upwards [P1] with v h
    exact ⟨((d3 _).add_const _).const_mul _, mul_ne_zero (mul_ne_zero r5 (by norm_num)) (mul_ne_zero three_ne_zero (pow_ne_zero 2 h))⟩
  · filter_upwards [hn] with v hv
    obtain ⟨-, -, -, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 hv
    have f : (κ * v) ^ 3 + (1 + r) ^ 3 = (κ * v + 1 + r) * ((κ * v) ^ 2 - (1 + r) * (κ * v) + (4 + 2 * r)) := by linear_combination (κ * v + 1 + r) * hr
    rw [f, ← (complex_cubic_square_root_twenty_squares hε hp hr hq hw2).1]
    simp only [mul_inv]; ring
  · filter_upwards [hn, P2] with v hv h
    obtain ⟨-, y0, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 hv
    rw [fy] at y0
    have q1 := right_ne_zero_of_mul y0
    refine ⟨((dL _ _).fun_mul ((dQ _).fun_inv q1)).congr_deriv ?_, mul_ne_zero h (inv_ne_zero (pow_ne_zero 2 q1))⟩
    field_simp
    ring
  · filter_upwards [hn] with v hv
    obtain ⟨s0, y0, w0, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 hv
    have f := (complex_cubic_square_root_twenty_squares hε hp hr hq hw2).2.1
    have ha : s * p * (1 + r) * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹ =
        p * (1 + r) * (1 + κ * v) * (q * (ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹))⁻¹ := by simp only [mul_inv, inv_inv]; ring
    rw [ha]
    generalize ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹ = w at *
    generalize κ * v = y at *
    have e : 1 + ε * (p * (1 + r) * (1 + y) * (q * w)⁻¹) ^ 2 = ((q * w) ^ 2 + ε * (p * (1 + r) * (1 + y)) ^ 2) * ((q * w) ^ 2)⁻¹ := by field_simp
    rw [fy] at y0 hw2
    have y1 := left_ne_zero_of_mul y0
    have y2 := right_ne_zero_of_mul y0
    rw [e, f, mul_pow, hq, hw2]
    field_simp
    ring
  · filter_upwards [hn, P3] with v hv h
    obtain ⟨-, y0, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 hv
    rw [fy] at y0
    have q1 := right_ne_zero_of_mul y0
    refine ⟨((dL _ _).fun_mul ((dQ _).fun_inv q1)).congr_deriv ?_, mul_ne_zero h (inv_ne_zero (pow_ne_zero 2 q1))⟩
    field_simp
    ring
  · filter_upwards [hn] with v hv
    obtain ⟨s0, y0, w0, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 hv
    have f := (complex_cubic_square_root_twenty_squares hε hp hr hq hw2).2.2.1
    have ha : s * (1 + -1 * r) * p * (1 + κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹ =
        (1 - r) * p * (1 + κ * v) * (q * (ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹))⁻¹ := by simp only [mul_inv, inv_inv]; ring
    rw [ha]
    generalize ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹ = w at *
    generalize κ * v = y at *
    have e : 1 + -ε * ((1 - r) * p * (1 + y) * (q * w)⁻¹) ^ 2 = ((q * w) ^ 2 + -ε * ((1 - r) * p * (1 + y)) ^ 2) * ((q * w) ^ 2)⁻¹ := by field_simp
    rw [fy] at y0 hw2
    have y1 := left_ne_zero_of_mul y0
    have y2 := right_ne_zero_of_mul y0
    rw [e, f, mul_pow, hq, hw2]
    field_simp
    ring
  · filter_upwards [hn, P4] with v hv h
    obtain ⟨-, y0, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 hv
    refine ⟨(((((((hasDerivAt_id' _).const_mul 2).const_sub (1 + r)).fun_pow 2).fun_mul (((d3 _).const_add 1).fun_inv y0)).const_mul (r * 2⁻¹)).const_sub 1).congr_deriv ?_,
      mul_ne_zero (mul_ne_zero (mul_ne_zero r0 (by norm_num)) h) (inv_ne_zero (pow_ne_zero 2 y0))⟩
    push_cast
    field_simp
    ring
  · filter_upwards [hn] with v hv
    obtain ⟨s0, y0, w0, hw2, -⟩ := complex_sqrt_of_cubic_binomial_normalized hε hs hκ a0 hv
    have ha : s * p * (1 + r + -2 * κ * v) * (q * ComplexFunctions.sqrt (a + b * v ^ 3))⁻¹ =
        p * (1 + r - 2 * (κ * v)) * (q * (ComplexFunctions.sqrt (a + b * v ^ 3) * s⁻¹))⁻¹ := by simp only [mul_inv, inv_inv]; ring
    rw [ha, mul_pow, inv_pow, mul_pow, mul_pow q, hp, hq, hw2]
    field_simp
    ring

/-- The power `3/2` over ℂ is defined exactly off the cut. -/
theorem complexWithHeads_powDefined_three_halves_iff (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (3 * 2⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℂ) = k) ↔ _
  exact or_iff_left_of_imp fun ⟨_, k, h⟩ => (three_half_ne_int k h).elim

/-- `3/2` is not an integer. -/
theorem three_halves_int_or_iff {Q : ℤ → Prop} {p : Prop} : ((∃ n : ℤ, (3 * 2⁻¹ : ℂ) = n ∧ Q n) ∨ p) ↔ p :=
  or_iff_right fun ⟨n, h, _⟩ => three_half_ne_int n h

/-- The principal power `3/2` is the cube of the square root. -/
theorem complex_cpow_three_halves (z : ℂ) : z ^ (3 * 2⁻¹ : ℂ) = ComplexFunctions.sqrt z ^ 3 := Complex.cpow_nat_mul z 3 2⁻¹

/-- The principal cube root of 2. -/
theorem complex_cube_root_two : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 ∧ (2 : ℂ) ^ (3⁻¹ : ℂ) ≠ 0 :=
  ⟨by simp, Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)⟩

/-- For `b² c² - 20 a b c d - 8 a² d² = 0`, the printed `(b c - 10 a d)/(6 a d)` is a square root of 3. -/
theorem cubic_square_root_twenty_ratio {a b c d : ℂ} (a0 : a ≠ 0) (d0 : d ≠ 0)
    (hc : b ^ 2 * c ^ 2 + -1 * 20 * a * b * c * d + -1 * 8 * a ^ 2 * d ^ 2 = 0)
    (hR : (b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹ ∈ Complex.slitPlane ∨ (b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹ = 0) :
    b * c = (10 + 6 * ((b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹)) * (a * d) ∧ ((b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹) ^ 2 = 3 ∧
      (b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹ ≠ 0 ∧ (b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹ ∈ Complex.slitPlane := by
  have h : b * c = (10 + 6 * ((b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹)) * (a * d) := by
    field_simp
    ring
  have hr : ((b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹) ^ 2 = 3 := by
    generalize (b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹ = r at *
    refine mul_left_cancel₀ (mul_ne_zero (show (36 : ℂ) ≠ 0 by norm_num) (pow_ne_zero 2 (mul_ne_zero a0 d0))) ?_
    linear_combination hc - (b * c + (10 + 6 * r) * (a * d) - 20 * (a * d)) * h
  have r0 : (b * c + -1 * 10 * a * d) * (6 * a * d)⁻¹ ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  exact ⟨h, hr, r0, hR.resolve_right r0⟩

end OSR.Toolkit
