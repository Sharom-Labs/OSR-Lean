module

public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi

@[expose] public section

/-!
# The elliptic integrals: agreement with Legendre's integrals

`Heads.realEllipticF`, `realEllipticE`, and `realEllipticPi` take the parameter `m`.  For `m = k²` they are
Legendre's integrals (DLMF 19.2.4, 19.2.5, and 19.2.7) with the modulus `k`, for `k² < 1` and, for the third
kind, the characteristic `α² < 1`.  These are the integrals and the restrictions that the Tau Ceti library uses
(`TauCeti/Analysis/SpecialFunctions/EllipticIntegral/Legendre.lean`: `legendreF φ k`, `legendreE φ k`, and
`legendrePi φ k α²`).  OSR does not depend on that library, so the integrals are written out here, and the proofs
are OSR's own.  With `m = k²` and `n = α²`, there `k² < 1` and `α² < 1` need no condition on `φ`.

The functions over ℂ have the same values there.  No rule imports this module.
-/

namespace OSR.MappingEvidence

open OSR.Heads intervalIntegral

theorem rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) : x ^ (-1 / 2 : ℝ) = (√x)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx]
  norm_num

theorem one_sub_mul_sin_sq_pos {k : ℝ} (hk : k < 1) (θ : ℝ) : 0 < 1 - k * Real.sin θ ^ 2 :=
  (realEllipticDomain_of_lt_one hk θ).pos

/-- First kind, `F(φ, k)` (DLMF 19.2.4). -/
theorem realEllipticF_eq_legendre_integral {k : ℝ} (hk : k ^ 2 < 1) (φ : ℝ) :
    realEllipticF φ (k ^ 2) = ∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
  integral_congr fun θ _ => (rpow_neg_half_eq_inv_sqrt (one_sub_mul_sin_sq_pos hk θ).le).symm

/-- Second kind, `E(φ, k)` (DLMF 19.2.5). -/
theorem realEllipticE_eq_legendre_integral (k φ : ℝ) :
    realEllipticE φ (k ^ 2) = ∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) :=
  integral_congr fun _ _ => Real.sqrt_eq_rpow _

/-- Third kind, `Π(φ, α², k)` (DLMF 19.2.7). -/
theorem realEllipticPi_eq_legendre_integral {k α2 : ℝ} (hk : k ^ 2 < 1) (hα : α2 < 1) (φ : ℝ) :
    realEllipticPi α2 φ (k ^ 2) =
      ∫ θ in (0 : ℝ)..φ, (1 - α2 * Real.sin θ ^ 2)⁻¹ * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [realEllipticPi, ite_eq_right fun h => by linarith [h.1]]
  exact integral_congr fun θ _ => by
    beta_reduce
    rw [rpow_neg_half_eq_inv_sqrt (one_sub_mul_sin_sq_pos hk θ).le, mul_inv]

/-- For `k² < 1` and `α² < 1` the three functions are defined for every `φ`. -/
theorem realEllipticDomain_and_realEllipticPiDomain_of_lt_one {k α2 : ℝ} (hk : k ^ 2 < 1) (hα : α2 < 1) (φ : ℝ) :
    RealEllipticDomain φ (k ^ 2) ∧ RealEllipticPiDomain α2 φ (k ^ 2) :=
  ⟨realEllipticDomain_of_lt_one hk φ, realEllipticDomain_of_lt_one hk φ, (one_sub_mul_sin_sq_pos hα φ).ne', fun h => absurd h hα.ne⟩

/-- Over ℂ, the first kind has the same value. -/
theorem complexEllipticF_eq_legendre_integral {k : ℝ} (hk : k ^ 2 < 1) (φ : ℝ) :
    complexEllipticF φ ((k ^ 2 : ℝ) : ℂ) = (∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) := by
  rw [complexEllipticF_ofReal (realEllipticDomain_and_realEllipticPiDomain_of_lt_one hk zero_lt_one φ).1, realEllipticF_eq_legendre_integral hk]

/-- Over ℂ, the second kind has the same value. -/
theorem complexEllipticE_eq_legendre_integral {k : ℝ} (hk : k ^ 2 < 1) (φ : ℝ) :
    complexEllipticE φ ((k ^ 2 : ℝ) : ℂ) = (∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) : ℝ) := by
  rw [complexEllipticE_ofReal (realEllipticDomain_and_realEllipticPiDomain_of_lt_one hk zero_lt_one φ).1, realEllipticE_eq_legendre_integral]

/-- Over ℂ, the third kind has the same value, and it is defined. -/
theorem complexEllipticPi_eq_legendre_integral {k α2 : ℝ} (hk : k ^ 2 < 1) (hα : α2 < 1) (φ : ℝ) :
    ComplexEllipticPiDomain α2 φ ((k ^ 2 : ℝ) : ℂ) ∧ complexEllipticPi α2 φ ((k ^ 2 : ℝ) : ℂ) =
      (∫ θ in (0 : ℝ)..φ, (1 - α2 * Real.sin θ ^ 2)⁻¹ * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) := by
  have h : ComplexEllipticPiDomain α2 φ ((k ^ 2 : ℝ) : ℂ) := by
    refine ⟨ofReal_sin_sq_mem_ellipticPlane.2 (one_sub_mul_sin_sq_pos hk φ), ofReal_sin_sq_mem_ellipticPlane.2 (one_sub_mul_sin_sq_pos hα φ), ?_⟩
    rintro (h | h | ⟨-, h⟩)
    · exact absurd (Complex.ofReal_eq_one.1 h) hα.ne
    · exact absurd (Complex.ofReal_eq_one.1 h) hk.ne
    · exact absurd h.2 (by simpa using hα.le)
  exact ⟨h, by rw [complexEllipticPi_ofReal (realEllipticDomain_and_realEllipticPiDomain_of_lt_one hk hα φ).2 h, realEllipticPi_eq_legendre_integral hk hα]⟩

end OSR.MappingEvidence
