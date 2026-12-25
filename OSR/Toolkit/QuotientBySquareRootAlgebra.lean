module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import OSR.Core.FractionalEntry
import OSR.Toolkit.MathlibImports

@[expose] public section

/-!
# The algebra of substitutions `y = N/√D`

For each radicand: the numerator of the derivative of `y`, and the denominator of the new integrand.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]

/-- The algebra of `y = (A + B x)²/√(a + b x² + c x⁴)` (RUBI 1.2.2.8 #11). With `β = b e²/(c d²)` and `u = e x/d`, the
conditions say `β² + 12 β = 12`, and `a`, `B` are multiples of `c d⁴/e⁴` and `A e/d`. -/
theorem even_quartic_quotient {a b c d e A B x : 𝕜} (A0 : A ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (h1 : c ^ 2 * d ^ 6 + a * e ^ 4 * (13 * c * d ^ 2 + b * e ^ 2) = 0)
    (h2 : b ^ 2 * e ^ 4 + -1 * 12 * c * d ^ 2 * (c * d ^ 2 + -1 * b * e ^ 2) = 0)
    (h3 : 4 * A * c * d * e + B * (2 * c * d ^ 2 + -1 * b * e ^ 2) = 0)
    (hD : a + b * x ^ 2 + c * x ^ 4 ≠ 0) (hx : d + e * x ≠ 0) :
    (6 * A ^ 3 * B * d + 3 * A ^ 4 * e) * (a + b * x ^ 2 + c * x ^ 4) - a * e * (A + B * x) ^ 4 ≠ 0 ∧
      -1 * A ^ 2 * (B * d + A * e) * ((A + B * x) * (2 * B * (a + b * x ^ 2 + c * x ^ 4) -
        (A + B * x) * (b * x + 2 * c * x ^ 3))) * (d + e * x) = e * (A + B * x) *
          ((6 * A ^ 3 * B * d + 3 * A ^ 4 * e) * (a + b * x ^ 2 + c * x ^ 4) - a * e * (A + B * x) ^ 4) := by
  obtain ⟨β, rfl⟩ : ∃ β, b = β * c * d ^ 2 * (e ^ 2)⁻¹ := ⟨b * e ^ 2 * (c * d ^ 2)⁻¹, by field_simp⟩
  obtain ⟨u, rfl⟩ : ∃ u, x = u * d * e⁻¹ := ⟨x * e * d⁻¹, by field_simp⟩
  have q : β ^ 2 + 12 * β - 12 = 0 := by
    have : c ^ 2 * d ^ 4 * (β ^ 2 + 12 * β - 12) = 0 := by rw [← h2]; field_simp; ring
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 4 d0))
  have ha : a = c * d ^ 4 * (β - 1) * (e ^ 4)⁻¹ := by
    have h4 : c * d ^ 2 * (c * d ^ 4 + a * e ^ 4 * (13 + β)) = 0 := by rw [← h1]; field_simp
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero c0 (pow_ne_zero 2 d0))
    field_simp
    linear_combination -(β - 1) * h5 + a * e ^ 4 * q
  have hB : B = -(A * e * (β + 14)) * (4 * d)⁻¹ := by
    have h4 : c * d * (4 * A * e + B * d * (2 - β)) = 0 := by rw [← h3]; field_simp; ring
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero c0 d0)
    field_simp
    linear_combination (β + 14) / 4 * h5 + B * d / 4 * q
  subst ha hB
  have u1 : 1 + u ≠ 0 := fun h => hx (by rw [show d + e * (u * d * e⁻¹) = d * (1 + u) by field_simp, h, mul_zero])
  have D1 : c * d ^ 4 * (β - 1) * (e ^ 4)⁻¹ + β * c * d ^ 2 * (e ^ 2)⁻¹ * (u * d * e⁻¹) ^ 2 + c * (u * d * e⁻¹) ^ 4 =
      c * d ^ 4 * (e ^ 4)⁻¹ * (β - 1 + β * u ^ 2 + u ^ 4) := by field_simp
  have D0 : β - 1 + β * u ^ 2 + u ^ 4 ≠ 0 := right_ne_zero_of_mul (D1 ▸ hD)
  have l0 : (β + 10) * u - β - 2 ≠ 0 := fun h => D0 (by
    linear_combination (3 * β / 32 + u ^ 3 * (β / 32 + 1 / 16) + u ^ 2 * (3 * β / 32 - 1 / 16) + u * (β / 32 + 1 / 16) - 1 / 16) * h +
      (-u ^ 4 / 32 - u ^ 3 / 16 + u ^ 2 / 16 - u / 16 + 3 / 32) * q)
  have H1 : (3 - 3 / 2 * (β + 14)) * (β - 1 + β * u ^ 2 + u ^ 4) - (β - 1) * (1 - (β + 14) * u / 4) ^ 4 =
      -((1 + u) ^ 3 * ((β + 10) * u - β - 2)) / 2 := by
    linear_combination (-β ^ 3 * u ^ 4 / 256 + β ^ 2 * (-43 * u ^ 4 / 256 + u ^ 3 / 16) +
      β * (-77 * u ^ 4 / 32 + 29 * u ^ 3 / 16 - 3 * u ^ 2 / 8) - 731 * u ^ 4 / 64 + 105 * u ^ 3 / 8 - 57 * u ^ 2 / 8 + u - 3 / 2) * q
  constructor
  · have e1 : (6 * A ^ 3 * (-(A * e * (β + 14)) * (4 * d)⁻¹) * d + 3 * A ^ 4 * e) *
        (c * d ^ 4 * (β - 1) * (e ^ 4)⁻¹ + β * c * d ^ 2 * (e ^ 2)⁻¹ * (u * d * e⁻¹) ^ 2 + c * (u * d * e⁻¹) ^ 4) -
        c * d ^ 4 * (β - 1) * (e ^ 4)⁻¹ * e * (A + -(A * e * (β + 14)) * (4 * d)⁻¹ * (u * d * e⁻¹)) ^ 4 =
        A ^ 4 * c * d ^ 4 * (e ^ 3)⁻¹ * ((3 - 3 / 2 * (β + 14)) * (β - 1 + β * u ^ 2 + u ^ 4) - (β - 1) * (1 - (β + 14) * u / 4) ^ 4) := by
      field_simp; ring
    rw [e1, H1]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 A0) c0) (pow_ne_zero 4 d0)) (inv_ne_zero (pow_ne_zero 3 e0))) ?_
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 3 u1) l0)) two_ne_zero
  · have E1 : -(1 - (β + 14) / 4) * (2 * (-(β + 14) / 4) * (β - 1 + β * u ^ 2 + u ^ 4) - (1 - (β + 14) * u / 4) * (β * u + 2 * u ^ 3)) * (1 + u) -
        ((3 - 3 / 2 * (β + 14)) * (β - 1 + β * u ^ 2 + u ^ 4) - (β - 1) * (1 - (β + 14) * u / 4) ^ 4) = 0 := by
      linear_combination (β ^ 3 * u ^ 4 / 256 + β ^ 2 * (43 * u ^ 4 / 256 - u ^ 3 / 16) + β * (77 * u ^ 4 / 32 - 15 * u ^ 3 / 8 + 5 * u ^ 2 / 16 - u / 8 - 1 / 8) +
        731 * u ^ 4 / 64 - 111 * u ^ 3 / 8 + 49 * u ^ 2 / 8 - 21 * u / 8 + 1 / 8) * q
    rw [← sub_eq_zero]
    have := congrArg (fun z => A ^ 5 * c * d ^ 4 * (e ^ 2)⁻¹ * (1 - (β + 14) * u / 4) * z) E1
    simp only [mul_zero] at this
    rw [← this]
    field_simp
    ring

/-- The algebra of `y = (1 + (1 + k) d x/c)/√(a + b x³)` for `k = (d e + 2 c f)/(c f)` (RUBI 1.4.3 #87). With
`β = b c³/(a d³)` and `u = d x/c`, the conditions say `β² = 20 β + 8` and `6 d e = c f (β - 22)`. -/
theorem cubic_quotient {a b c d e f x : 𝕜} (f0 : f ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (a0 : a ≠ 0)
    (h1 : b ^ 2 * c ^ 6 + -1 * 20 * a * b * c ^ 3 * d ^ 3 + -1 * 8 * a ^ 2 * d ^ 6 = 0)
    (h2 : 6 * a * d ^ 4 * e + -1 * c * f * (b * c ^ 3 + -1 * 22 * a * d ^ 3) = 0)
    (hD : a + b * x ^ 3 ≠ 0) (hx : c + d * x ≠ 0) :
    a + b * x ^ 3 + (3 + 2 * ((d * e + 2 * c * f) * (c * f)⁻¹)) * a *
        (1 + (1 + (d * e + 2 * c * f) * (c * f)⁻¹) * d * x * c⁻¹) ^ 2 ≠ 0 ∧
      (1 + (d * e + 2 * c * f) * (c * f)⁻¹) * e * d⁻¹ * ((1 + (d * e + 2 * c * f) * (c * f)⁻¹) * d * c⁻¹ * (a + b * x ^ 3) -
        (1 + (1 + (d * e + 2 * c * f) * (c * f)⁻¹) * d * x * c⁻¹) * (3 * b * x ^ 2) * 2⁻¹) * (c + d * x) = (e + f * x) *
          (a + b * x ^ 3 + (3 + 2 * ((d * e + 2 * c * f) * (c * f)⁻¹)) * a *
            (1 + (1 + (d * e + 2 * c * f) * (c * f)⁻¹) * d * x * c⁻¹) ^ 2) := by
  obtain ⟨β, rfl⟩ : ∃ β, b = β * a * d ^ 3 * (c ^ 3)⁻¹ := ⟨b * c ^ 3 * (a * d ^ 3)⁻¹, by field_simp⟩
  obtain ⟨u, rfl⟩ : ∃ u, x = u * c * d⁻¹ := ⟨x * d * c⁻¹, by field_simp⟩
  have q : β ^ 2 - 20 * β - 8 = 0 := by
    have : a ^ 2 * d ^ 6 * (β ^ 2 - 20 * β - 8) = 0 := by rw [← h1]; field_simp; ring
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 6 d0))
  have he : e = c * f * (β - 22) * (6 * d)⁻¹ := by
    have h4 : a * d ^ 3 * (6 * d * e - c * f * (β - 22)) = 0 := by rw [← h2]; field_simp; ring
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero a0 (pow_ne_zero 3 d0))
    field_simp
    linear_combination h5
  subst he
  have hk : (d * (c * f * (β - 22) * (6 * d)⁻¹) + 2 * c * f) * (c * f)⁻¹ = (β - 10) / 6 := by field_simp; ring
  rw [hk]
  have u1 : 1 + u ≠ 0 := fun h => hx (by field_simp; linear_combination c * h)
  have D1 : a + β * a * d ^ 3 * (c ^ 3)⁻¹ * (u * c * d⁻¹) ^ 3 = a * (1 + β * u ^ 3) := by field_simp
  have D0 : 1 + β * u ^ 3 ≠ 0 := right_ne_zero_of_mul (D1 ▸ hD)
  have l0 : 3 * β * u + β + 2 ≠ 0 := fun h => D0 (by
    linear_combination (-β / 36 + u ^ 2 / 3 + u * (4 / 9 - β / 36) + 11 / 18) * h + (u ^ 2 / 12 + u / 9 + 1 / 36) * q)
  have Y1 : 1 + (1 + (β - 10) / 6) * d * (u * c * d⁻¹) * c⁻¹ = 1 + (β - 4) * u / 6 := by field_simp; ring
  rw [D1, Y1]
  have H1 : 1 + β * u ^ 3 + (3 + 2 * ((β - 10) / 6)) * (1 + (β - 4) * u / 6) ^ 2 = (1 + u) ^ 2 * (3 * β * u + β + 2) / 3 := by
    linear_combination (β * u ^ 2 / 108 + 11 * u ^ 2 / 108 + u / 9) * q
  constructor
  · rw [show a * (1 + β * u ^ 3) + (3 + 2 * ((β - 10) / 6)) * a * (1 + (β - 4) * u / 6) ^ 2 =
      a * (1 + β * u ^ 3 + (3 + 2 * ((β - 10) / 6)) * (1 + (β - 4) * u / 6) ^ 2) by ring, H1]
    exact mul_ne_zero a0 (div_ne_zero (mul_ne_zero (pow_ne_zero 2 u1) l0) three_ne_zero)
  · have E1 : (1 + (β - 10) / 6) * (β - 22) / 6 * ((β - 4) / 6 * (1 + β * u ^ 3) - (1 + (β - 4) * u / 6) * (3 * β * u ^ 2) / 2) * (1 + u) -
        ((β - 22) / 6 + u) * (1 + β * u ^ 3 + (3 + 2 * ((β - 10) / 6)) * (1 + (β - 4) * u / 6) ^ 2) = 0 := by
      linear_combination (β ^ 2 * (-u ^ 4 / 432 - u ^ 3 / 432 - u ^ 2 / 648) + β * (5 * u ^ 4 / 216 - u ^ 3 / 36 - 2 * u ^ 2 / 81 - u / 72 + 1 / 216) -
        u ^ 3 / 54 + 10 * u ^ 2 / 81 + u / 12 - 11 / 108) * q
    rw [← sub_eq_zero]
    have := congrArg (fun z => a * c * f * d⁻¹ * z) E1
    simp only [mul_zero] at this
    rw [← this]
    field_simp
    ring

/-- The algebra of `y = (1 + (e + s) x/(2 d))/√(d + e x + f x²)` for `s² = e² - 4 d f` and `b d = a e` (RUBI 1.2.1.6 #27). -/
theorem quadratic_quotient {a b c d e f s x R : 𝕜} (d0 : d ≠ 0) (hs : s ^ 2 = e ^ 2 + -1 * 4 * d * f)
    (hb : b * d + -1 * a * e = 0) (hR : R ^ 2 = d + e * x + f * x ^ 2) (R0 : R ≠ 0) :
    1 + (e + s) * x * (2 * d)⁻¹ ≠ 0 ∧
      (e + s) * (2 * d)⁻¹ * (d + e * x + f * x ^ 2) - (1 + (e + s) * x * (2 * d)⁻¹) * (e + 2 * f * x) * 2⁻¹ =
        s * 2⁻¹ * (1 + (e + s) * x * (2 * d)⁻¹) ∧
      1 + -1 * d * ((1 + (e + s) * x * (2 * d)⁻¹) * R⁻¹) ^ 2 = -1 * s * x * (1 + (e + s) * x * (2 * d)⁻¹) * (R ^ 2)⁻¹ ∧
      c * e + -1 * b * f + -1 * e * (2 * c * d + -1 * b * e + 2 * a * f) * ((1 + (e + s) * x * (2 * d)⁻¹) * R⁻¹) ^ 2 +
        d ^ 2 * (c * e + -1 * b * f) * ((1 + (e + s) * x * (2 * d)⁻¹) * R⁻¹) ^ 4 =
          e * s ^ 2 * (1 + (e + s) * x * (2 * d)⁻¹) ^ 2 * (a + b * x + c * x ^ 2) * (R ^ 4)⁻¹ := by
  obtain rfl : b = a * e * d⁻¹ := by field_simp; linear_combination hb
  obtain rfl : f = (e ^ 2 - s ^ 2) * (4 * d)⁻¹ := by field_simp; linear_combination hs
  have hR4 : R ^ 4 = (d + e * x + (e ^ 2 - s ^ 2) * (4 * d)⁻¹ * x ^ 2) ^ 2 := by rw [← hR]; ring
  refine ⟨fun h => R0 ?_, ?_, ?_, ?_⟩
  · rw [← pow_eq_zero_iff two_ne_zero, hR]
    have : d + e * x + (e ^ 2 - s ^ 2) * (4 * d)⁻¹ * x ^ 2 = d * (1 + (e + s) * x * (2 * d)⁻¹) * (1 + (e - s) * x * (2 * d)⁻¹) := by
      field_simp; ring
    rw [this, h]; ring
  · field_simp; ring
  · rw [mul_pow, inv_pow, ← sub_eq_zero]
    have : (d + e * x + (e ^ 2 - s ^ 2) * (4 * d)⁻¹ * x ^ 2 - R ^ 2) * (R ^ 2)⁻¹ = 0 := by rw [hR]; ring
    rw [← neg_eq_zero, ← this]
    field_simp; ring
  · rw [mul_pow, mul_pow, inv_pow, inv_pow]
    have k2 := pow_ne_zero 2 R0
    have k4 := pow_ne_zero 4 R0
    have e4 : R ^ 4 = (R ^ 2) ^ 2 := by ring
    rw [e4] at hR4 ⊢
    rw [hR] at k2 ⊢
    generalize hG : d + e * x + (e ^ 2 - s ^ 2) * (4 * d)⁻¹ * x ^ 2 = G at k2 ⊢
    field_simp at hG ⊢
    linear_combination -e * ((d ^ 2 * 4 * c - (e ^ 2 - s ^ 2) * a) * (4 * d * G + (d * (d + e * x) * 4 + x ^ 2 * (e ^ 2 - s ^ 2))) -
      (4 * (d ^ 2 * c * 2 - e ^ 2 * a) + (e ^ 2 - s ^ 2) * a * 2) * (d * 2 + x * (e + s)) ^ 2) * hG
end

end OSR.Toolkit
