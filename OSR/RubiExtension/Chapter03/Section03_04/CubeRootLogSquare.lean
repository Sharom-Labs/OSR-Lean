module

public import OSR.FractionalPower.Functions
public import OSR.RubiExtension.Chapter03.Section03_04.LogAffineAtZero
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.RubiExtension.Chapter03.Section03_04.LogAffineReciprocal
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogParts
import OSR.Toolkit.BinomialHypergeometric

@[expose] public noncomputable section

/-! # The inverse cube-root logarithm square

Rationalizing the inverse cube root leaves the affine log at order −10.
Only one dilogarithm kernel is needed; all other steps use rational
primitives or raise a negative monomial order. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

section Parts

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private theorem square_parts {L V : K → K} {d e β y : K}
    (hy : y ≠ 0) (hL : HasDerivAt L (β*e/(d+e*y)) y)
    (hV : HasDerivAt V (y^(-9 : ℤ)*L y/(d+e*y)) y) :
    HasDerivAt (fun t => -(t^(-9 : ℤ)*(L t)^2)/9+2*β*e*V t/9)
      (y^(-10 : ℤ)*(L y)^2) y := by
  have hP := hasDerivAt_zpow (-9 : ℤ) y (.inl hy)
  have h := (((hP.mul (hL.pow 2)).neg.div_const 9).add ((hV.const_mul (2*β*e)).div_const 9))
  exact h.congr_deriv (by norm_num; ring)

private theorem monomial_log_parts {L R : K → K} {d e β y : K} {m : ℤ}
    (hy : y ≠ 0) (hm : m+1 ≠ 0) (hL : HasDerivAt L (β*e/(d+e*y)) y)
    (hR : HasDerivAt R (y^(m+1)/(d+e*y)) y) :
    HasDerivAt (fun t => (t^(m+1)*L t-β*e*R t)/((m : K)+1)) (y^m*L y) y := by
  have hP := hasDerivAt_zpow (m+1) y (.inl hy)
  have h := (((hP.mul hL).sub (hR.const_mul (β*e))).div_const ((m : K)+1))
  have h₁ : (m : K)+1 ≠ 0 := by exact_mod_cast hm
  apply h.congr_deriv
  rw [add_sub_cancel_right, Int.cast_add, Int.cast_one]
  field_simp [h₁]; ring

/-- Finite closure of the rational weights used by the worked problem. -/
private theorem rational_weights {E L : K → K} {β d e y : K}
    (hd : d ≠ 0) (he : e ≠ 0) (hβ : β ≠ 0) (hy : y ≠ 0) (hq : d+e*y ≠ 0)
    (hE : HasDerivAt E y⁻¹ y) (hL : HasDerivAt L (β*e/(d+e*y)) y) (n : ℕ) :
    ∃ R : K → K, HasDerivAt R (y^(-(n : ℤ))/(d+e*y)) y := by
  induction n with
  | zero =>
    have h := hL.div_const (β*e)
    exact ⟨_, h.congr_deriv (by simp; field_simp)⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := ih
    by_cases hn : n = 0
    · subst n
      have h := (hE.sub (hL.div_const β)).div_const d
      refine ⟨_, h.congr_deriv ?_⟩
      norm_num
      field_simp [hd, hβ, hy, hq, show y*e+d ≠ 0 by rwa [mul_comm y e, add_comm]]
      have hq' : y*e+d ≠ 0 := by rwa [mul_comm y e, add_comm]
      linear_combination -(mul_inv_cancel₀ hq')
    · let m : ℤ := -(↑(n+1) : ℤ)
      have hm : m+1 ≠ 0 := by dsimp [m]; omega
      have hm' : m+1 = -(n : ℤ) := by dsimp [m]; omega
      have hc := affine_integer_primitive (0 : K) 1 y m (by simp [hy]) (by
        simp only [one_mul]; exact_mod_cast hm)
      have hJ : HasDerivAt (fun t => t^(m+1)/((m : K)+1)) (y^m*(fun _ => (1 : K)) y) y := by
        simpa using hc
      have hI : HasDerivAt R (y^(m+1)*(fun _ => (1 : K)) y/(d+e*y)) y := by
        simpa [hm'] using hR
      exact ⟨_, raise_affine_reciprocal d e y m (fun _ => 1) _ R hd hy hq hJ hI |>.congr_deriv (by simp [m])⟩

/-- Reduce the exponent of the rationalized square, using the simple pole
primitive `J₁` and the coincident primitive at order zero. -/
private theorem log_weights {E L J₁ : K → K} {β d e y : K}
    (hd : d ≠ 0) (he : e ≠ 0) (hβ : β ≠ 0) (hy : y ≠ 0) (hq : d+e*y ≠ 0)
    (hE : HasDerivAt E y⁻¹ y) (hL : HasDerivAt L (β*e/(d+e*y)) y)
    (hJ₁ : HasDerivAt J₁ (L y/y) y) (n : ℕ) :
    ∃ I : K → K, HasDerivAt I (y^(-(n : ℤ))*L y/(d+e*y)) y := by
  induction n with
  | zero =>
    have h := (hL.pow 2).div_const (2*β*e)
    exact ⟨_, h.congr_deriv (by simp; field_simp [hβ, he, hq])⟩
  | succ n ih =>
    obtain ⟨I,hI⟩ := ih
    let m : ℤ := -(↑(n+1) : ℤ)
    have hm' : m+1 = -(n : ℤ) := by dsimp [m]; omega
    have hI' : HasDerivAt I (y^(m+1)*L y/(d+e*y)) y := by simpa [hm'] using hI
    have hJ : ∃ J : K → K, HasDerivAt J (y^m*L y) y := by
      by_cases hn : n = 0
      · subst n
        exact ⟨J₁, by simpa [m, div_eq_mul_inv, mul_comm] using hJ₁⟩
      · obtain ⟨R,hR⟩ := rational_weights hd he hβ hy hq hE hL n
        have hR' : HasDerivAt R (y^(m+1)/(d+e*y)) y := hm'.symm ▸ hR
        have hm : m+1 ≠ 0 := by rw [hm']; omega
        exact ⟨_, monomial_log_parts hy hm hL hR'⟩
    obtain ⟨J,hJ⟩ := hJ
    exact ⟨_, raise_affine_reciprocal d e y m L J I hd hy hq hJ hI'⟩

/-- The rationalized work input has a primitive on any chart with the
branch-safe zero-pole kernel. -/
theorem inverse_cube_root_log_square_chart {E L J₁ : K → K} {β d e y : K}
    (hd : d ≠ 0) (he : e ≠ 0) (hβ : β ≠ 0) (hy : y ≠ 0) (hq : d+e*y ≠ 0)
    (hE : HasDerivAt E y⁻¹ y) (hL : HasDerivAt L (β*e/(d+e*y)) y)
    (hJ₁ : HasDerivAt J₁ (L y/y) y) :
    ∃ F : K → K, HasDerivAt F ((-3)*y^(-10 : ℤ)*(L y)^2) y := by
  obtain ⟨V,hV⟩ := log_weights hd he hβ hy hq hE hL hJ₁ 9
  have h := square_parts hy hL hV
  exact ⟨_, (h.const_mul (-3)).congr_deriv (by ring)⟩

end Parts

section Pullback

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : OSR.FieldInterpretation K} {P : PowerExtension I}

/-- Pull the rationalized primitive back through the actual inverse cube root. -/
theorem inverse_cube_root_log_square_pullback (D : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {x : K} {F L : K → K} (hx : P.powDefined x (1/3))
    (hF : let y := (P.pow x (1/3))⁻¹; HasDerivAt F ((-3)*y^(-10 : ℤ)*(L y)^2) y) :
    HasDerivAt (fun t => F ((P.pow t (1/3))⁻¹)) (x^2*(L ((P.pow x (1/3))⁻¹))^2) x := by
  let r := P.pow x (1/3)
  have hx' := D.ne_zero _ _ hx
  have hr := A.ne_zero _ _ hx
  have hc : r^3 = x := by
    have h := (A.mul_int x (1/3) 3 hx).2
    norm_num at h
    rw [D.pow_one] at h
    exact h.symm
  have hD := (D.deriv x (1/3) hx).inv hr
  have hpow : P.pow x (1/3-1) = r*x⁻¹ := by
    rw [D.pow_eq_pow_mul_zpow (-1 : ℤ) hx' (p := 1/3) (by norm_num)]
    simp [r]
  apply (hF.comp x hD).congr_deriv
  change (-3)*r⁻¹^(-10 : ℤ)*(L r⁻¹)^2 * (-((1/3)*P.pow x (1/3-1))/r^2) = _
  change _ = x^2*(L r⁻¹)^2
  have hh : r⁻¹^(-10 : ℤ) = r^(10 : ℕ) := by
    rw [inv_zpow, ← zpow_neg]
    norm_num
  rw [hpow, hh, ← hc]
  have hr' : r ≠ 0 := hr
  field_simp [hr']

end Pullback

/-- The real work input, with the affine letter distinct from zero. -/
theorem worked52334_real (a b c d e p x : ℝ)
    (hx : PowerExtension.real.powDefined x (1/3))
    (hd : d ≠ 0) (he : e ≠ 0) (hβ : b*p ≠ 0)
    (hQ : PowerExtension.real.powDefined (d+e*(PowerExtension.real.pow x (1/3))⁻¹) p)
    (hz : -e*(PowerExtension.real.pow x (1/3))⁻¹/d < 1)
    (hA : 0 < affineLogArg PowerExtension.real c d e p ((PowerExtension.real.pow x (1/3))⁻¹)) :
    ∃ F : ℝ → ℝ, HasDerivAt F (x^2*(a+b*Real.log
      (c*PowerExtension.real.pow (d+e/(PowerExtension.real.pow x (1/3))) p))^2) x := by
  let y := (PowerExtension.real.pow x (1/3))⁻¹
  let L := affineLog PowerExtension.real Real.log a b c d e p
  have hy : y ≠ 0 := inv_ne_zero (PowerAlgebraLaws.real.ne_zero _ _ hx)
  have hq := PowerDerivativeLaws.real.ne_zero _ _ hQ
  have hL := affineLog_derivative (a := a) (b := b) PowerDerivativeLaws.real Real.log hQ hA.ne'
    (Real.hasDerivAt_log hA.ne')
  have hJ := rubiExtension03_04AffineLogAtZero_holds_real a b c d e p y hd he hy hz hQ hA
  obtain ⟨G,hG⟩ := inverse_cube_root_log_square_chart (L := L) hd he hβ hy hq (Real.hasDerivAt_log hy) hL hJ
  have h := inverse_cube_root_log_square_pullback PowerDerivativeLaws.real PowerAlgebraLaws.real hx hG
  exact ⟨_, by simpa [L, affineLog, affineLogArg, div_eq_mul_inv] using h⟩

/-- The complex work input on the direct dilogarithm chart. -/
theorem worked52334_complex (a b c d e p x : ℂ)
    (hx : PowerExtension.complex.powDefined x (1/3))
    (hd : d ≠ 0) (he : e ≠ 0) (hβ : b*p ≠ 0)
    (hy : (PowerExtension.complex.pow x (1/3))⁻¹ ∈ Complex.slitPlane)
    (hz : -e*(PowerExtension.complex.pow x (1/3))⁻¹/d ∈ Heads.polyLogPlane)
    (hQ : PowerExtension.complex.powDefined (d+e*(PowerExtension.complex.pow x (1/3))⁻¹) p)
    (hA : affineLogArg PowerExtension.complex c d e p ((PowerExtension.complex.pow x (1/3))⁻¹) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F (x^2*(a+b*Complex.log
      (c*PowerExtension.complex.pow (d+e/(PowerExtension.complex.pow x (1/3))) p))^2) x := by
  let y := (PowerExtension.complex.pow x (1/3))⁻¹
  let L := affineLog PowerExtension.complex Complex.log a b c d e p
  have hq := PowerDerivativeLaws.complex.ne_zero _ _ hQ
  have hL := affineLog_derivative (a := a) (b := b) PowerDerivativeLaws.complex Complex.log hQ
    (Complex.slitPlane_ne_zero hA) (Complex.hasDerivAt_log hA)
  have hJ := rubiExtension03_04AffineLogAtZero_holds_complex a b c d e p y hd he hy hz hQ hA
  obtain ⟨G,hG⟩ := inverse_cube_root_log_square_chart (L := L) hd he hβ (Complex.slitPlane_ne_zero hy) hq
    (Complex.hasDerivAt_log hy) hL hJ
  have h := inverse_cube_root_log_square_pullback PowerDerivativeLaws.complex PowerAlgebraLaws.complex hx hG
  exact ⟨_, by simpa [L, affineLog, affineLogArg, div_eq_mul_inv] using h⟩

private theorem rationalized_square_monomial {K : Type} [NontriviallyNormedField K] [CharZero K]
    {L : K → K} {β y : K} (hy : y ≠ 0) (hL : HasDerivAt L (β/y) y) :
    ∃ F : K → K, HasDerivAt F ((-3)*y^(-10 : ℤ)*(L y)^2) y := by
  let B := fun t => (L t)^2+2*β*L t/9+2*β^2/81
  have dB : HasDerivAt B (2*L y*(β/y)+2*β*(β/y)/9) y := by
    apply (((hL.pow 2).add ((hL.const_mul (2*β)).div_const 9)).add_const (2*β^2/81)).congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  have dp := hasDerivAt_zpow (-9 : ℤ) y (.inl hy)
  refine ⟨_, ((dp.mul dB).div_const 3).congr_deriv ?_⟩
  norm_num [B]
  have hp : y^(-9 : ℤ) = y^(-10 : ℤ)*y := by
    rw [show (-9 : ℤ) = -10+1 by norm_num, zpow_add₀ hy, zpow_one]
  norm_num at hp
  rw [hp]
  field_simp [hy]
  ring

private theorem rationalized_square_log_slope {K : Type} [NontriviallyNormedField K] [CharZero K]
    {L E : K → K} {β d e y : K} (hy : y ≠ 0) (hq : d+e*y ≠ 0)
    (hL : HasDerivAt L (β*e/(d+e*y)) y) (hE : HasDerivAt E y⁻¹ y)
    (hJ : d ≠ 0 → e ≠ 0 → ∃ J : K → K, HasDerivAt J (L y/y) y) :
    ∃ F : K → K, HasDerivAt F ((-3)*y^(-10 : ℤ)*(L y)^2) y := by
  by_cases hs : β*e = 0
  · apply rationalized_square_monomial (β := 0) hy
    simpa only [hs, zero_div] using hL
  have hβ : β ≠ 0 := fun h => hs (by simp [h])
  have he : e ≠ 0 := fun h => hs (by simp [h])
  by_cases hd : d = 0
  · apply rationalized_square_monomial (β := β) hy
    exact hL.congr_deriv (by rw [hd, zero_add]; field_simp)
  · obtain ⟨J,dJ⟩ := hJ hd he
    exact inverse_cube_root_log_square_chart hd he hβ hy hq hE hL dJ

/-- Local coverage on the written source domain, including stationary and
monomial affine letters. The alternate zero-pole charts are used inside
the proof, not as additional selectors of the written Rubi rule. -/
theorem inverse_cube_root_log_square_cover_real (a b c d e p x : ℝ)
    (hx : PowerExtension.real.powDefined x (1/3))
    (hQ : PowerExtension.real.powDefined (d+e*(PowerExtension.real.pow x (1/3))⁻¹) p)
    (hA : 0 < affineLogArg PowerExtension.real c d e p ((PowerExtension.real.pow x (1/3))⁻¹)) :
    ∃ F : ℝ → ℝ, HasDerivAt F (x^2*(a+b*Real.log
      (c*PowerExtension.real.pow (d+e/(PowerExtension.real.pow x (1/3))) p))^2) x := by
  let y := (PowerExtension.real.pow x (1/3))⁻¹
  let L := affineLog PowerExtension.real Real.log a b c d e p
  have hy : y ≠ 0 := inv_ne_zero (PowerAlgebraLaws.real.ne_zero _ _ hx)
  have hq := PowerDerivativeLaws.real.ne_zero _ _ hQ
  have hL := affineLog_derivative (a := a) (b := b) PowerDerivativeLaws.real Real.log hQ
    hA.ne' (Real.hasDerivAt_log hA.ne')
  obtain ⟨G,dG⟩ := rationalized_square_log_slope (L := L) hy hq hL (Real.hasDerivAt_log hy) (by
    intro hd he
    by_cases hz : 0 < -e*y/d
    · exact ⟨_, released_affine_log_at_zero_real a b c d e p y hd he hy hz hQ hA⟩
    · have hlt : -e*y/d < 1 := (le_of_not_gt hz).trans_lt zero_lt_one
      exact ⟨_, rubiExtension03_04AffineLogAtZero_holds_real a b c d e p y hd he hy hlt hQ hA⟩)
  have h := inverse_cube_root_log_square_pullback PowerDerivativeLaws.real PowerAlgebraLaws.real hx dG
  exact ⟨_, by simpa [L, affineLog, affineLogArg, div_eq_mul_inv] using h⟩

/-- Local coverage on the written source domain, including stationary and
monomial affine letters. The alternate zero-pole charts are used inside
the proof, not as additional selectors of the written Rubi rule. -/
theorem inverse_cube_root_log_square_cover_complex (a b c d e p x : ℂ)
    (hx : PowerExtension.complex.powDefined x (1/3))
    (hQ : PowerExtension.complex.powDefined (d+e*(PowerExtension.complex.pow x (1/3))⁻¹) p)
    (hA : affineLogArg PowerExtension.complex c d e p ((PowerExtension.complex.pow x (1/3))⁻¹) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F (x^2*(a+b*Complex.log
      (c*PowerExtension.complex.pow (d+e/(PowerExtension.complex.pow x (1/3))) p))^2) x := by
  let y := (PowerExtension.complex.pow x (1/3))⁻¹
  let L := affineLog PowerExtension.complex Complex.log a b c d e p
  have hy : y ≠ 0 := inv_ne_zero (PowerAlgebraLaws.complex.ne_zero _ _ hx)
  have hq := PowerDerivativeLaws.complex.ne_zero _ _ hQ
  have hL := affineLog_derivative (a := a) (b := b) PowerDerivativeLaws.complex Complex.log hQ
    (Complex.slitPlane_ne_zero hA) (Complex.hasDerivAt_log hA)
  have hx₀ := PowerDerivativeLaws.complex.ne_zero _ _ hx
  have hr : 0 < (x^(1/3 : ℂ)).re :=
    OSR.Toolkit.cpow_re_pos_of_small_order hx₀ (by norm_num) (by norm_num) (by norm_num)
  have hyCut : y ∈ Complex.slitPlane := by
    left
    change 0 < ((x^(1/3 : ℂ))⁻¹).re
    rw [Complex.inv_re]
    exact div_pos hr (Complex.normSq_pos.2 (PowerAlgebraLaws.complex.ne_zero _ _ hx))
  obtain ⟨G,dG⟩ := rationalized_square_log_slope (L := L) hy hq hL (Complex.hasDerivAt_log hyCut) (by
    intro hd he
    by_cases hz : -e*y/d ∈ Complex.slitPlane
    · exact ⟨_, released_affine_log_at_zero_complex a b c d e p y hd he hy hz hQ hA⟩
    · have hle : (-e*y/d).re ≤ 0 := le_of_not_gt (fun h => hz (.inl h))
      have hcut : -e*y/d ∈ Heads.polyLogPlane := .inr (hle.trans_lt zero_lt_one)
      exact ⟨_, rubiExtension03_04AffineLogAtZero_holds_complex a b c d e p y hd he hyCut hcut hQ hA⟩)
  have h := inverse_cube_root_log_square_pullback PowerDerivativeLaws.complex PowerAlgebraLaws.complex hx dG
  exact ⟨_, by simpa [L, affineLog, affineLogArg, div_eq_mul_inv] using h⟩

/-- At a stationary logarithm there is no cube-root substitution. The
constant factor uses the written value; this identity does not extend
the source across a pole in its original syntax. -/
theorem inverse_cube_root_stationary_real (a b c d e p x : ℝ)
    (h : b = 0 ∨ p = 0 ∨ e = 0) :
    let L := fun t : ℝ => a+b*Real.log
      (c*PowerExtension.real.pow (d+e/PowerExtension.real.pow t (1/3)) p)
    HasDerivAt (fun t => t^3*(L t)^2/3) (x^2*(L x)^2) x := by
  intro L
  have dX := (((hasDerivAt_id' x).pow 3).mul_const
    ((L x)^2)).div_const 3
  have dX' : HasDerivAt (fun t => t^3*(L x)^2/3) (x^2*(L x)^2) x :=
    dX.congr_deriv (by norm_num; ring)
  convert dX' using 1
  funext t
  rcases h with rfl | rfl | rfl
  all_goals simp [L, PowerExtension.real]

/-- The constant complex logarithm can use its principal value on the
cut, since the constant factor is not differentiated. -/
theorem inverse_cube_root_stationary_complex (a b c d e p x : ℂ)
    (h : b = 0 ∨ p = 0 ∨ e = 0) :
    let L := fun t : ℂ => a+b*Complex.log
      (c*PowerExtension.complex.pow (d+e/PowerExtension.complex.pow t (1/3)) p)
    HasDerivAt (fun t => t^3*(L t)^2/3) (x^2*(L x)^2) x := by
  intro L
  have dX := (((hasDerivAt_id' x).pow 3).mul_const
    ((L x)^2)).div_const 3
  have dX' : HasDerivAt (fun t => t^3*(L x)^2/3) (x^2*(L x)^2) x :=
    dX.congr_deriv (by norm_num; ring)
  convert dX' using 1
  funext t
  rcases h with rfl | rfl | rfl
  all_goals simp [L, PowerExtension.complex]

end OSR.RubiExtension.Logarithms
