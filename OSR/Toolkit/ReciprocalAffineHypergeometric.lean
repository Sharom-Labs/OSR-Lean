module

public import OSR.HeadSemantics
public import OSR.Toolkit.Hypergeometric2F1
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Complex

@[expose] public section
noncomputable section

/-! A quadratic power after taking the reciprocal of the affine factor.
The new hypergeometric parameter is `1/2`, independently of the powers in
Rubi's formula. No square root of the discriminant is taken. -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter Topology

private theorem hasDerivAt_normalized_mul_terminating_series {E : HeadInterpretation ℂ}
    {b p t R z' : ℂ} {y z : ℂ → ℂ} (hb : ¬IsNonpositiveInteger b)
    (hp : IsNonpositiveInteger (-p)) (hB : 1-z t ≠ 0) (hz : HasDerivAt z z' t)
    (hy : HasDerivAt y (b * R - p * (z' / (1-z t)) * y t) t) (e : y t * z' = R * z t) :
    HasDerivAt (fun x => y x * (1-z x)^(-p) * hypergeometric2F1 b (-p) (b+1) (z x)) (b*R) t := by
  let K := PowerDerivativeLaws.complexWithHeads E
  let B := 1-z t
  obtain ⟨n, hn⟩ := hp
  have hm : -p = ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; exact hn
  have hd : (PowerExtension.complexWithHeads E).powDefined B (-p) :=
    hm.symm ▸ K.int_defined _ _ hB
  have dP := K.hasDerivAt_comp_div (f := fun x => 1-z x) (t := t) hd (hz.const_sub 1)
  have dY : HasDerivAt (fun x => y x * (1-z x)^(-p)) (b*(R * B^(-p))) t := by
    refine (hy.fun_mul dP).congr_deriv ?_
    change (b * R - p * (z' / B) * y t) * B^(-p) + y t * (-p * B^(-p) * -z' / B) = _
    ring
  have rel : (y t * (1-z t)^(-p)) * z' = (R * B^(-p)) * z t := by
    change (y t * B^(-p)) * z' = _
    linear_combination B^(-p) * e
  refine (hasDerivAt_mul_hypergeometric2F1_complex hb (.inr ⟨n, hn⟩) dY hz rel).congr_deriv ?_
  rw [Complex.cpow_neg]
  field_simp [show B^p ≠ 0 from Complex.cpow_ne_zero_iff.mpr (Or.inl hB)]
  rfl

/-- Common normalized derivative. `Y` is an affine function of `1/L` and
`k Y² + H = e² Q / L²`. This identity is used only for logarithmic
derivatives: splitting complex powers of a product is not needed. -/
theorem hasDerivAt_reciprocal_affine_hypergeometric2F1 {E : HeadInterpretation ℂ}
    {L Q Y : ℂ → ℂ} {e qd k H m p t : ℂ}
    (he : e ≠ 0) (hH : H ≠ 0) (hm : m + 2 * p + 2 = 0)
    (dL : HasDerivAt L e t) (dQ : HasDerivAt Q qd t)
    (dY : HasDerivAt Y (-e / L t ^ 2) t)
    (hW : ∀ᶠ x in 𝓝 t, k * Y x ^ 2 + H = e ^ 2 * Q x / L x ^ 2)
    (hL : (PowerExtension.complexWithHeads E).powDefined (L t) m)
    (hQ : (PowerExtension.complexWithHeads E).powDefined (Q t) p)
    (hcut : 1 - (-k * Y t ^ 2 / H) ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-p)) :
    HasDerivAt (fun x => (Y x * L x ^ (m + 2) * Q x ^ p * (1 - (-k * Y x ^ 2 / H)) ^ (-p) *
      hypergeometric2F1 (1/2) (-p) (3/2) (-k * Y x ^ 2 / H)) / (-e)) (L t ^ m * Q t ^ p) t := by
  let K := PowerDerivativeLaws.complexWithHeads E
  let u := -e / L t ^ 2
  let z := fun x => -k * Y x ^ 2 / H
  let zd := -k * (2 * Y t * u) / H
  let V := fun x => L x ^ (m + 2) * Q x ^ p
  let W := fun x => k * Y x ^ 2 + H
  let y := fun x => Y x * V x
  let R := 2 * u * V t
  have hL0 : L t ≠ 0 := K.ne_zero _ _ hL
  have hQ0 : Q t ≠ 0 := K.ne_zero _ _ hQ
  have hW0 : W t ≠ 0 := by
    change k * Y t ^ 2 + H ≠ 0
    rw [hW.self_of_nhds]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ he) hQ0) (pow_ne_zero _ hL0)
  have dW₁ : HasDerivAt W (k * (2 * Y t * u)) t := by
    simpa [W, pow_one] using ((dY.pow 2).const_mul k).const_add H
  have dW₂ : HasDerivAt W ((e ^ 2 * qd * L t ^ 2 - e ^ 2 * Q t * (2 * L t * e)) / (L t ^ 2)^2) t := by
    have hd := (dQ.const_mul (e ^ 2)).fun_div (dL.pow 2) (pow_ne_zero _ hL0)
    have hEq : W =ᶠ[𝓝 t] (fun x => e ^ 2 * Q x / L x ^ 2) := hW
    simpa [pow_one] using hd.congr_of_eventuallyEq hEq
  have h₁ : 1-z t = W t / H := by dsimp only [z,W]; field_simp; ring
  have dlog : zd / (1-z t) = -(qd / Q t - 2 * e / L t) := by
    have h₂ : zd / (W t / H) = -(k * (2 * Y t * u)) / W t := by
      dsimp only [zd]; field_simp
    rw [h₁, h₂, dW₁.unique dW₂]
    change _ / (k * Y t ^ 2 + H) = _
    rw [hW.self_of_nhds]
    field_simp [hL0,hQ0,he]
  have dV : HasDerivAt V (-p * (zd / (1-z t)) * V t) t := by
    have dLp := K.hasDerivAt_comp_div (f := L) (t := t) (p := m+2)
      (K.defined_of_eq_add_int 2 hL (by norm_num)) dL
    have dQp := K.hasDerivAt_comp_div (f := Q) (t := t) hQ dQ
    refine (dLp.fun_mul dQp).congr_deriv ?_
    change ((m+2) * L t ^ (m+2) * e / L t) * Q t ^ p + L t ^ (m+2) * (p * Q t ^ p * qd / Q t) = _
    rw [dlog]
    dsimp only [V]
    rw [show m+2 = -2*p by linear_combination hm]
    ring
  have dz : HasDerivAt z zd t := by
    simpa [z, zd, pow_one] using ((dY.pow 2).const_mul (-k)).div_const H
  have dy : HasDerivAt y ((1/2 : ℂ) * R - p * (zd / (1-z t)) * y t) t := by
    refine (dY.fun_mul dV).congr_deriv ?_
    dsimp only [R, y]
    ring
  have rel : y t * zd = R * z t := by dsimp only [y, R, zd, z]; ring
  have hr : ¬IsNonpositiveInteger (1/2 : ℂ) := by
    rintro ⟨n, hn⟩
    have h : (1/2 : ℝ) = -(n : ℝ) := by
      have hh := congrArg Complex.re hn
      norm_num [Complex.div_re, Complex.normSq_apply] at hh ⊢
      exact hh
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have main : HasDerivAt (fun x => y x * (1-z x)^(-p) * hypergeometric2F1 (1/2) (-p) (1/2+1) (z x)) ((1/2)*R) t := by
    rcases hcut with hcut | hp
    · exact hasDerivAt_normalized_mul_hypergeometric2F1_complex hr hcut dz dy rel
    · exact hasDerivAt_normalized_mul_terminating_series (E := E) hr hp (h₁.symm ▸ div_ne_zero hW0 hH) dz dy rel
  refine (main.div_const (-e)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · dsimp only [R, u, V]
    rw [Complex.cpow_add _ _ hL0, Complex.cpow_ofNat]
    field_simp [hL0, he]
  · apply Eventually.of_forall
    intro x
    simp [y, V, z, show (2 : ℂ)⁻¹ + 1 = 3/2 by ring, mul_assoc]

/-- Completing the square in the reciprocal affine variable gives
`e² Q/L² = k (1/L + j/(2k))² + H`. -/
theorem reciprocal_affine_complete_square {a b c d e k j H t : ℂ}
    (hk : k ≠ 0) (hl : d + e * t ≠ 0)
    (ek : k = e^2*a - e*b*d + c*d^2) (ej : j = b*e - 2*c*d)
    (eH : H = c - j^2 / (4*k)) :
    k * ((d + e*t)⁻¹ + j/(2*k))^2 + H = e^2*(a+b*t+c*t^2)/(d+e*t)^2 := by
  rw [eH]
  calc
    _ = (k + j*(d+e*t) + c*(d+e*t)^2)/(d+e*t)^2 := by field_simp [hk,hl]; ring
    _ = _ := by rw [ek,ej]; ring_nf

theorem hasDerivAt_reciprocal_affine_shift {d e s t : ℂ} (hl : d + e*t ≠ 0) :
    HasDerivAt (fun x => (d + e*x)⁻¹ + s) (-e/(d+e*t)^2) t := by
  have h : HasDerivAt (fun x => d + e*x) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  exact (h.fun_inv hl).add_const s

/-- At the sole critical value `Y = 0`, the cut expression is `1`.
Elsewhere it has nonzero derivative. -/
theorem frequently_reciprocal_affine_cut {d e s k H t : ℂ}
    (he : e ≠ 0) (hk : k ≠ 0) (hH : H ≠ 0) (hl : d+e*t ≠ 0) :
    ∃ᶠ x in 𝓝 t, 1 - (-k * ((d+e*x)⁻¹+s)^2 / H) ∈ Complex.slitPlane := by
  have dy := hasDerivAt_reciprocal_affine_shift (s := s) hl
  have dc := (((dy.pow 2).const_mul (-k)).div_const H).const_sub 1
  by_cases hy : (d+e*t)⁻¹+s = 0
  · have h : ∀ᶠ x in 𝓝 t, 1 - (-k * ((d+e*x)⁻¹+s)^2 / H) ∈ Complex.slitPlane :=
      dc.continuousAt (Complex.isOpen_slitPlane.mem_nhds (by simp [hy, Complex.one_mem_slitPlane]))
    exact h.frequently
  · apply frequently_mem_slitPlane_of_hasDerivAt dc
    simp [he, hk, hH, hl, hy]

end OSR.Toolkit
