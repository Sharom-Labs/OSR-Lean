module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The slopes in the antiderivatives of `x / ((a + b x³) √(c + d x³))`

For `a d = 4 b c`, and for `b² c² - 20 a b c d - 8 a² d² = 0` with the two binomials exchanged, over any field with derivatives. Here `w`
is the square root over a constant, with `w² = ε (1 + (κ x)³)` and `ε² = 1`, and `F` and `G` are the two inverse tangents, whose slopes are
`(1 ± ε u²)⁻¹` where `1 ± ε u²` is in a set `U` without 0: the complex plane without the branch cut, or the real numbers other than 0.
-/

@[expose] public section

namespace OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The derivative of `F (N/D)` for a function `F` with slope `(1 + ε u²)⁻¹` where `1 + ε u²` is in a set without 0. -/
theorem hasDerivAt_quotient_of_mem {F : 𝕜 → 𝕜} {ε : 𝕜} {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U) (hF : ∀ u, 1 + ε * u ^ 2 ∈ U → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u)
    {N D : 𝕜 → 𝕜} {N' D' t : 𝕜} (hN : HasDerivAt N N' t) (hD : HasDerivAt D D' t) (D0 : D t ≠ 0) (h : 1 + ε * (N t * (D t)⁻¹) ^ 2 ∈ U) :
    HasDerivAt (fun v => F (N v * (D v)⁻¹)) ((N' * D t - N t * D') * (D t ^ 2 + ε * N t ^ 2)⁻¹) t := by
  refine ((hF _ h).comp t (hN.fun_mul (hD.fun_inv D0))).congr_deriv ?_
  have h1 : D t ^ 2 + ε * N t ^ 2 = D t ^ 2 * (1 + ε * (N t * (D t)⁻¹) ^ 2) := by field_simp
  have h2 := ne_of_mem_of_not_mem h hU
  rw [h1, mul_inv]
  generalize (1 + ε * (N t * (D t)⁻¹) ^ 2)⁻¹ = R
  field_simp
  ring

/-- One plus or minus the squares of the arguments in the rules with `a d = 4 b c`, over their denominators. -/
theorem cubic_square_root_four_squares {ε β r y w : 𝕜} (hε : ε ^ 2 = 1) (hβ : β ^ 3 = 2) (hr : r ^ 2 = 3) (hw2 : w ^ 2 = ε * (1 + y ^ 3)) :
    1 + -ε * w ^ 2 = -y ^ 3 ∧
      1 + ε * (w * r⁻¹) ^ 2 = (4 + y ^ 3) * 3⁻¹ ∧
      w ^ 2 + ε * (r * (1 + β * y)) ^ 2 = ε * (y + β ^ 2) ^ 3 ∧
      w ^ 2 + -ε * (1 - β * y) ^ 2 = ε * (y * (y ^ 2 - β ^ 2 * y + 2 * β)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -ε * hw2 - (1 + y ^ 3) * hε
  · rw [mul_pow, inv_pow, hr]
    linear_combination (3⁻¹ : 𝕜) * (ε * hw2 + (1 + y ^ 3) * hε)
  · linear_combination hw2 + ε * (1 + β * y) ^ 2 * hr - ε * (3 * β * y + β ^ 3 + 2) * hβ
  · linear_combination hw2

/-- The two terms with slopes `(1 + ε u²)⁻¹`. -/
theorem hasDerivAt_cubic_square_root_four_first_terms {F w : 𝕜 → 𝕜} {ε β κ r w' t : 𝕜} {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U)
    (hF : ∀ u, 1 + ε * u ^ 2 ∈ U → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u) (hε : ε ^ 2 = 1) (hβ : β ^ 3 = 2) (hr : r ^ 2 = 3)
    (hw : HasDerivAt w w' t) (hw2 : w t ^ 2 = ε * (1 + (κ * t) ^ 3)) (hw' : 2 * w t * w' = 3 * ε * κ ^ 3 * t ^ 2) (w0 : w t ≠ 0)
    (h2 : 1 + ε * (w t * r⁻¹) ^ 2 ∈ U) (h3 : 1 + ε * (r * (1 + β * (κ * t)) * (w t)⁻¹) ^ 2 ∈ U) :
    κ * t + β ^ 2 ≠ 0 ∧ (κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β ≠ 0 ∧
    HasDerivAt (fun v => ε * r * F (w v * r⁻¹) - r * F (r * (1 + β * (κ * v)) * (w v)⁻¹))
      (3 * κ * (2 * w t)⁻¹ * (6 * β ^ 2 * (κ * t) * ((κ * t + β ^ 2) * ((κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β))⁻¹ -
        (β ^ 2 + 2 * (κ * t) - β * (κ * t) ^ 2) * ((κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β)⁻¹)) t := by
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have y' : HasDerivAt (fun v => β * (κ * v)) (β * (κ * 1)) t := ((hasDerivAt_id' t).const_mul κ).const_mul β
  have d2 := (hF _ h2).comp t (hw.mul_const r⁻¹)
  have d3 := hasDerivAt_quotient_of_mem hU hF ((y'.const_add 1).const_mul r) hw w0 h3
  have e2 := ne_of_mem_of_not_mem h2 hU
  obtain ⟨-, f2, f3, -⟩ := cubic_square_root_four_squares hε hβ hr hw2
  rw [f2] at e2
  have f : 4 + (κ * t) ^ 3 = (κ * t + β ^ 2) * ((κ * t) ^ 2 - β ^ 2 * (κ * t) + 2 * β) := by linear_combination (κ * t * β - 2) * hβ
  rw [f] at e2
  have p1 := left_ne_zero_of_mul (left_ne_zero_of_mul e2)
  have p2 := right_ne_zero_of_mul (left_ne_zero_of_mul e2)
  refine ⟨p1, p2, ((d2.const_mul (ε * r)).fun_sub (d3.const_mul r)).congr_deriv ?_⟩
  clear d2 d3 h2 h3 hw y' e2
  generalize w t = w at *
  obtain ⟨y, hy⟩ : ∃ y, y = κ * t := ⟨_, rfl⟩
  have hw'' : w' = 3 * ε * κ * y ^ 2 * (2 * w)⁻¹ := by rw [hy]; field_simp; linear_combination hw'
  rw [← hy] at hw2 f2 f3 f p1 p2 ⊢
  have n3 : r * (β * (κ * 1)) * w - r * (1 + β * y) * w' = -(r * ε * κ * (y + β ^ 2) ^ 2 * (β * y - 1) * (2 * w)⁻¹) := by
    rw [hw'']; field_simp
    linear_combination (2 * β * κ) * hw2 + (y * β ^ 2 * ε * κ + 2 * y ^ 2 * ε * κ - β * ε * κ) * hβ
  rw [n3, f2, f3, f, hw'']
  clear f f2 f3 n3 hw2 hw' hw''
  generalize hQ : y ^ 2 - β ^ 2 * y + 2 * β = Q at *
  generalize hA : y + β ^ 2 = A at *
  field_simp
  linear_combination (9 * y ^ 2 * κ) * hε + (Q * y * β * κ - Q * κ) * hr + (-(3 * y * β * κ - 3 * κ)) * hQ + (-(-3 * y ^ 2 * β * κ + 3 * β ^ 2 * κ + 6 * y * κ)) * hA + (-6 * y ^ 2 * κ + 3 * β * κ) * hβ

/-- **The inverse tangents of the rules with `a d = 4 b c`**, for `y = κ x` and `w² = ε (1 + y³)`. -/
theorem hasDerivAt_cubic_square_root_four {F G w : 𝕜 → 𝕜} {ε β κ r w' t : 𝕜}
    {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U) (hF : ∀ u, 1 + ε * u ^ 2 ∈ U → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -ε * u ^ 2 ∈ U → HasDerivAt G (1 + -ε * u ^ 2)⁻¹ u) (hε : ε ^ 2 = 1) (hβ : β ^ 3 = 2) (hr : r ^ 2 = 3)
    (hw : HasDerivAt w w' t) (hw2 : w t ^ 2 = ε * (1 + (κ * t) ^ 3)) (hw' : 2 * w t * w' = 3 * ε * κ ^ 3 * t ^ 2) (w0 : w t ≠ 0)
    (h1 : 1 + -ε * w t ^ 2 ∈ U) (h2 : 1 + ε * (w t * r⁻¹) ^ 2 ∈ U)
    (h3 : 1 + ε * (r * (1 + β * (κ * t)) * (w t)⁻¹) ^ 2 ∈ U) (h4 : 1 + -ε * ((1 - β * (κ * t)) * (w t)⁻¹) ^ 2 ∈ U) :
    HasDerivAt (fun v => ε * G (w v) + ε * r * F (w v * r⁻¹) - r * F (r * (1 + β * (κ * v)) * (w v)⁻¹) - 3 * G ((1 - β * (κ * v)) * (w v)⁻¹))
      (9 * β ^ 2 * κ ^ 2 * t * (w t * (4 + (κ * t) ^ 3))⁻¹) t := by
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have y' : HasDerivAt (fun v => β * (κ * v)) (β * (κ * 1)) t := ((hasDerivAt_id' t).const_mul κ).const_mul β
  have d1 := (hG _ h1).comp t hw
  have d2 := (hF _ h2).comp t (hw.mul_const r⁻¹)
  have d3 := hasDerivAt_quotient_of_mem hU hF ((y'.const_add 1).const_mul r) hw w0 h3
  have d4 := hasDerivAt_quotient_of_mem hU hG (y'.const_sub 1) hw w0 h4
  refine ((((d1.const_mul ε).fun_add (d2.const_mul (ε * r))).fun_sub (d3.const_mul r)).fun_sub (d4.const_mul 3)).congr_deriv ?_
  have e1 := (ne_of_mem_of_not_mem h1 hU)
  have e2 := (ne_of_mem_of_not_mem h2 hU)
  clear d1 d2 d3 d4 h1 h2 h3 h4 hw y'
  generalize w t = w at *
  obtain ⟨y, hy⟩ : ∃ y, y = κ * t := ⟨_, rfl⟩
  have hw'' : w' = 3 * ε * κ * y ^ 2 * (2 * w)⁻¹ := by rw [hy]; field_simp; linear_combination hw'
  rw [← hy] at hw2 ⊢
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have β0 : β ≠ 0 := fun h => by norm_num [h] at hβ
  obtain ⟨f1, f2, f3, f4⟩ := cubic_square_root_four_squares hε hβ hr hw2
  rw [f1] at e1
  rw [f2] at e2
  have y0 : y ≠ 0 := fun h => e1 (by rw [h]; ring)
  have J0 : 4 + y ^ 3 ≠ 0 := left_ne_zero_of_mul e2
  have f : 4 + y ^ 3 = (y + β ^ 2) * (y ^ 2 - β ^ 2 * y + 2 * β) := by linear_combination (y * β - 2) * hβ
  rw [f] at J0
  have p1 := left_ne_zero_of_mul J0
  have p2 := right_ne_zero_of_mul J0
  have n3 : r * (β * (κ * 1)) * w - r * (1 + β * y) * w' = -(r * ε * κ * (y + β ^ 2) ^ 2 * (β * y - 1) * (2 * w)⁻¹) := by
    rw [hw'']; field_simp
    linear_combination (2 * β * κ) * hw2 + (y * β ^ 2 * ε * κ + 2 * y ^ 2 * ε * κ - β * ε * κ) * hβ
  have n4 : -(β * (κ * 1)) * w - (1 - β * y) * w' = ε * κ * (β * y ^ 3 - 3 * y ^ 2 - 2 * β) * (2 * w)⁻¹ := by
    rw [hw'']; field_simp
    linear_combination (-2 * β * κ) * hw2
  rw [n3, n4, f1, f2, f3, f4, f, hw'']
  rw [show 9 * β ^ 2 * κ ^ 2 * t = 9 * β ^ 2 * κ * y by rw [hy]; ring]
  clear f f3 f4 n3 n4 hw2 hw' hw''
  generalize hQ : y ^ 2 - β ^ 2 * y + 2 * β = Q at *
  field_simp
  linear_combination (-3 * Q * β ^ 2 * κ + 9 * y ^ 3 * κ - 3 * Q * y * κ) * hε + (Q * y ^ 2 * β * κ - Q * y * κ) * hr + (-(3 * y ^ 2 * β * κ - 3 * β ^ 2 * κ - 6 * y * κ)) * hQ + (-6 * y ^ 3 * κ + 3 * y * β * κ) * hβ

/-- One plus or minus the squares of the arguments in the rules with `b² c² - 20 a b c d - 8 a² d² = 0`, over their denominators. -/
theorem cubic_square_root_twenty_squares {ε σ p q r y w : 𝕜} (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1) (hp : p ^ 2 = σ * r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2) (hw2 : w ^ 2 = ε * (1 + y ^ 3)) :
    1 + ε * σ * ((1 - r) * w * (q * p ^ 3)⁻¹) ^ 2 = (2 * r - 3) * 9⁻¹ * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r))) ∧
      (q * w) ^ 2 + ε * σ * (p * (1 + r) * (1 + y)) ^ 2 = 2 * ε * ((1 + y) * (y + 1 + r) ^ 2) ∧
      (q * w) ^ 2 + -(ε * σ) * ((1 - r) * p * (1 + y)) ^ 2 = 2 * ε * ((1 + y) * (y + 1 - r) ^ 2) ∧
      (q * w) ^ 2 + -(ε * σ) * (p * (1 + r - 2 * y)) ^ 2 = 2 * ε * ((y + 1 - r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r))) := by
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have σ0 : σ ≠ 0 := fun h => by norm_num [h] at hσ
  have p0 : p ≠ 0 := fun h => r0 (by simpa [h, σ0] using hp.symm)
  have q0 : q ≠ 0 := fun h => by norm_num [h] at hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ((1 - r) * w * (q * p ^ 3)⁻¹) ^ 2 = (1 - r) ^ 2 * w ^ 2 * (2 * (σ * r ^ 3))⁻¹ := by
      rw [← hq, show σ * r ^ 3 = (p ^ 2) ^ 3 by rw [hp]; linear_combination -(σ * r ^ 3) * hσ]; field_simp
    rw [this, hw2]; field_simp
    linear_combination (9 * r ^ 2 * y ^ 3 - 18 * r * y ^ 3 + 9 * y ^ 3 + 9 * r ^ 2 - 18 * r + 9) * hε + (-4 * r ^ 2 * y ^ 3 + 4 * r ^ 4 * y + 6 * r * y ^ 3 - 6 * r ^ 3 * y - 8 * r ^ 4 - 12 * r ^ 3 - 3 * y ^ 3 - 4 * r ^ 2 + 6 * r - 3) * hr
  · linear_combination (q ^ 2) * hw2 + (y ^ 3 * ε + ε) * hq + (r ^ 2 * σ * y ^ 2 * ε + 2 * r * σ * y ^ 2 * ε + 2 * r ^ 2 * σ * y * ε + 4 * r * σ * y * ε + r ^ 2 * σ * ε + σ * y ^ 2 * ε + 2 * r * σ * ε + 2 * σ * y * ε + σ * ε) * hp + (r ^ 3 * y ^ 2 * ε + 2 * r ^ 2 * y ^ 2 * ε + 2 * r ^ 3 * y * ε + r * y ^ 2 * ε + 4 * r ^ 2 * y * ε + r ^ 3 * ε + 2 * r * y * ε + 2 * r ^ 2 * ε + r * ε) * hσ + (r * y ^ 2 * ε + 2 * r * y * ε + 2 * y ^ 2 * ε + r * ε + 2 * y * ε) * hr
  · linear_combination (q ^ 2) * hw2 + (y ^ 3 * ε + ε) * hq + (-r ^ 2 * σ * y ^ 2 * ε + 2 * r * σ * y ^ 2 * ε - 2 * r ^ 2 * σ * y * ε + 4 * r * σ * y * ε - r ^ 2 * σ * ε - σ * y ^ 2 * ε + 2 * r * σ * ε - 2 * σ * y * ε - σ * ε) * hp + (-r ^ 3 * y ^ 2 * ε + 2 * r ^ 2 * y ^ 2 * ε - 2 * r ^ 3 * y * ε - r * y ^ 2 * ε + 4 * r ^ 2 * y * ε - r ^ 3 * ε - 2 * r * y * ε + 2 * r ^ 2 * ε - r * ε) * hσ + (-r * y ^ 2 * ε - 2 * r * y * ε + 2 * y ^ 2 * ε - r * ε + 2 * y * ε) * hr
  · linear_combination (q ^ 2) * hw2 + (y ^ 3 * ε + ε) * hq + (4 * r * σ * y * ε - r ^ 2 * σ * ε - 4 * σ * y ^ 2 * ε - 2 * r * σ * ε + 4 * σ * y * ε - σ * ε) * hp + (-4 * r * y ^ 2 * ε + 4 * r ^ 2 * y * ε - r ^ 3 * ε + 4 * r * y * ε - 2 * r ^ 2 * ε - r * ε) * hσ + (-r * ε + 2 * y * ε + 2 * ε) * hr

/-- The slopes in the rules with `b² c² - 20 a b c d - 8 a² d² = 0`, for `r² = 3` and `y³ + (1 + r)³ = (y + 1 + r) Q`. -/
theorem cubic_square_root_slopes_sum {r y : 𝕜} (hr : r ^ 2 = 3) (n1 : y + 1 + r ≠ 0) (n2 : y + 1 - r ≠ 0) (n3 : y ^ 2 - (1 + r) * y + (4 + 2 * r) ≠ 0) :
    -((1 + r) * y ^ 2 * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)))⁻¹) - (1 + r) * r * 6⁻¹ * (y + 1 - r) * (y + 1 + r)⁻¹ -
      (1 - r) * 6⁻¹ * (y + 1 + r) * (y + 1 - r)⁻¹ +
      3⁻¹ * (2 * y ^ 3 - 3 * (1 + r) * y ^ 2 - 4) * ((y + 1 - r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)))⁻¹ =
    -(4 * (2 + r) * y * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)))⁻¹) := by
  generalize hQ : y ^ 2 - (1 + r) * y + (4 + 2 * r) = Q at *
  generalize hA : y + 1 + r = A at *
  generalize hB : y + 1 - r = B at *
  field_simp
  linear_combination (-(-3 * B ^ 2 * r ^ 2 + 3 * A ^ 2 * r - 3 * B ^ 2 * r - 3 * A ^ 2)) * hQ + (-(3 * A * r * y ^ 2 - 3 * A * r ^ 2 * y + 3 * r * y ^ 3 - 3 * r ^ 3 * y + 6 * A * r ^ 2 - 3 * A * y ^ 2 - 18 * r * y ^ 2 + 3 * r ^ 2 * y + 6 * r ^ 3 + 9 * y ^ 3 + 6 * A * r + 3 * A * y + 9 * r * y + 12 * r ^ 2 - 18 * y ^ 2 - 12 * A - 6 * r - 9 * y - 36)) * hA + (-(-3 * B * r ^ 2 * y ^ 2 + 3 * B * r ^ 3 * y - 3 * r ^ 2 * y ^ 3 + 6 * r ^ 3 * y ^ 2 - 3 * r ^ 4 * y - 3 * B * r * y ^ 2 + 6 * B * r ^ 2 * y - 6 * B * r ^ 3 - 3 * r * y ^ 3 + 6 * r ^ 2 * y ^ 2 - 9 * r ^ 3 * y + 6 * r ^ 4 + 3 * B * r * y - 18 * B * r ^ 2 - 18 * r * y ^ 2 - 15 * r ^ 2 * y + 12 * r ^ 3 - 12 * B * r + 63 * r * y - 6 * r ^ 2 - 18 * y ^ 2 - 12 * r + 144 * y)) * hB + (9 * r * y ^ 3 - 9 * r ^ 2 * y ^ 2 + 3 * r ^ 3 * y - 3 * y ^ 4 - 12 * r * y ^ 2 + 9 * r ^ 2 * y - 6 * r ^ 3 + 9 * y ^ 3 + 33 * r * y - 33 * y ^ 2 + 18 * r - 33 * y + 12) * hr

/-- The first two of the four terms, with slopes `(1 + ε σ u²)⁻¹`. -/
theorem hasDerivAt_cubic_square_root_twenty_first_terms {F w : 𝕜 → 𝕜} {ε σ κ p q r w' t : 𝕜} {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U)
    (hF : ∀ u, 1 + ε * σ * u ^ 2 ∈ U → HasDerivAt F (1 + ε * σ * u ^ 2)⁻¹ u) (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1) (hp : p ^ 2 = σ * r) (hr : r ^ 2 = 3)
    (hq : q ^ 2 = 2) (hw : HasDerivAt w w' t) (hw2 : w t ^ 2 = ε * (1 + (κ * t) ^ 3)) (hw' : 2 * w t * w' = 3 * ε * κ ^ 3 * t ^ 2) (w0 : w t ≠ 0)
    (h1 : 1 + ε * σ * ((1 - r) * w t * (q * p ^ 3)⁻¹) ^ 2 ∈ U) (h2 : 1 + ε * σ * (p * (1 + r) * (1 + κ * t) * (q * w t)⁻¹) ^ 2 ∈ U) :
    κ * t + 1 + r ≠ 0 ∧ (κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r) ≠ 0 ∧
    HasDerivAt (fun v => ε * σ * (3 * p ^ 3)⁻¹ * F ((1 - r) * w v * (q * p ^ 3)⁻¹) + σ * (2 * p ^ 3)⁻¹ * F (p * (1 + r) * (1 + κ * v) * (q * w v)⁻¹))
      (κ * (2 * q * w t)⁻¹ * (-((1 + r) * (κ * t) ^ 2 * ((κ * t + 1 + r) * ((κ * t) ^ 2 - (1 + r) * (κ * t) + (4 + 2 * r)))⁻¹) -
        (1 + r) * r * 6⁻¹ * (κ * t + 1 - r) * (κ * t + 1 + r)⁻¹)) t := by
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have σ0 : σ ≠ 0 := fun h => by norm_num [h] at hσ
  have p0 : p ≠ 0 := fun h => r0 (by simpa [h, σ0] using hp.symm)
  have q0 : q ≠ 0 := fun h => by norm_num [h] at hq
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have y' : HasDerivAt (fun v => κ * v) (κ * 1) t := (hasDerivAt_id' t).const_mul κ
  have dw := hw.const_mul q
  have qw := mul_ne_zero q0 w0
  have d1 := (hF _ h1).comp t ((hw.const_mul (1 - r)).mul_const (q * p ^ 3)⁻¹)
  have d2 := hasDerivAt_quotient_of_mem hU hF ((y'.const_add 1).const_mul (p * (1 + r))) dw qw h2
  have e1 := ne_of_mem_of_not_mem h1 hU
  have e2 : (q * w t) ^ 2 + ε * σ * (p * (1 + r) * (1 + κ * t)) ^ 2 ≠ 0 := by
    have : (q * w t) ^ 2 + ε * σ * (p * (1 + r) * (1 + κ * t)) ^ 2 = (q * w t) ^ 2 * (1 + ε * σ * (p * (1 + r) * (1 + κ * t) * (q * w t)⁻¹) ^ 2) := by field_simp
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 qw) (ne_of_mem_of_not_mem h2 hU)
  obtain ⟨f1, f2, -, -⟩ := cubic_square_root_twenty_squares hε hσ hp hr hq hw2
  rw [f1] at e1
  rw [f2] at e2
  have a0 := left_ne_zero_of_mul (right_ne_zero_of_mul e1)
  have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul e1)
  refine ⟨a0, c0, ((d1.const_mul (ε * σ * (3 * p ^ 3)⁻¹)).fun_add (d2.const_mul (σ * (2 * p ^ 3)⁻¹))).congr_deriv ?_⟩
  clear d1 d2 h1 h2 hw y' dw
  generalize w t = w at *
  obtain ⟨y, hy⟩ : ∃ y, y = κ * t := ⟨_, rfl⟩
  have hw'' : w' = 3 * ε * κ * y ^ 2 * (2 * w)⁻¹ := by rw [hy]; field_simp; linear_combination hw'
  rw [← hy] at hw2 f1 f2 e1 e2 a0 c0 ⊢
  have n2 : p * (1 + r) * (κ * 1) * (q * w) - p * (1 + r) * (1 + y) * (q * w') =
      -(p * q * (1 + r) * ε * κ * (1 + y) * (y + 1 + r) * (y + 1 - r) * (2 * w)⁻¹) := by
    rw [hw'']; field_simp
    linear_combination (2 * r * κ + 2 * κ) * hw2 + (-r * y * ε * κ - r * ε * κ - y * ε * κ - ε * κ) * hr
  have y1 := left_ne_zero_of_mul (right_ne_zero_of_mul e2)
  have r3 : 2 * r - 3 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul e1)
  rw [n2, f1, f2, hw'']
  clear f1 f2 n2 e1 e2 hw2 hw' hw''
  have k1 : (1 - r) * (r ^ 3 * (2 * r - 3))⁻¹ = -(1 + r) * 9⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_iff (mul_ne_zero (pow_ne_zero 3 r0) r3)]
    linear_combination (2/9 * r ^ 3 - 1/9 * r ^ 2 + 1/3 * r - 1/3) * hr
  have T1 : ε * σ * (3 * p ^ 3)⁻¹ * (((2 * r - 3) * 9⁻¹ * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r))))⁻¹ * ((1 - r) * (3 * ε * κ * y ^ 2 * (2 * w)⁻¹) * (q * p ^ 3)⁻¹)) =
      κ * (2 * q * w)⁻¹ * -((1 + r) * y ^ 2 * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)))⁻¹) := by
    generalize y ^ 2 - (1 + r) * y + (4 + 2 * r) = Q at *
    generalize y + 1 + r = A at *
    have h : (p ^ 3 * p ^ 3)⁻¹ = σ * (r ^ 3)⁻¹ := by
      rw [show p ^ 3 * p ^ 3 = (p ^ 2) ^ 3 by ring, hp]
      field_simp
      linear_combination -(σ ^ 2 + 1) * hσ
    rw [mul_inv (r ^ 3)] at k1
    rw [mul_inv ((2 * r - 3) * 9⁻¹), mul_inv (2 * r - 3)]
    linear_combination ((1 - r) * 9 * y ^ 2 * κ * ε ^ 2 * σ * (2 * r - 3)⁻¹ * (A * Q)⁻¹ * (2 * q * w)⁻¹) * h +
      (κ * (2 * q * w)⁻¹ * y ^ 2 * (A * Q)⁻¹ * 9 * ε ^ 2 * σ ^ 2) * k1 - ((1 + r) * κ * (2 * q * w)⁻¹ * y ^ 2 * (A * Q)⁻¹) * (σ ^ 2 * hε + hσ)
  have T2 : σ * (2 * p ^ 3)⁻¹ * (-(p * q * (1 + r) * ε * κ * (1 + y) * (y + 1 + r) * (y + 1 - r) * (2 * w)⁻¹) * (2 * ε * ((1 + y) * (y + 1 + r) ^ 2))⁻¹) =
      κ * (2 * q * w)⁻¹ * -((1 + r) * r * 6⁻¹ * (y + 1 - r) * (y + 1 + r)⁻¹) := by
    generalize y + 1 + r = A at *
    generalize y + 1 - r = B at *
    field_simp
    linear_combination -(6 * σ * (1 + r) * κ * B) * hq + 4 * r * (1 + r) * κ * B * hp + 4 * σ * (1 + r) * κ * B * hr
  rw [T1, T2]
  ring

/-- **The inverse tangents of the rules with `b² c² - 20 a b c d - 8 a² d² = 0`**, for `y = κ x`, `w² = ε (1 + y³)`, `p² = r`, `r² = 3` and `q² = 2`. -/
theorem hasDerivAt_cubic_square_root_twenty {F G w : 𝕜 → 𝕜} {ε σ κ p q r w' t : 𝕜}
    {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U) (hF : ∀ u, 1 + ε * σ * u ^ 2 ∈ U → HasDerivAt F (1 + ε * σ * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -(ε * σ) * u ^ 2 ∈ U → HasDerivAt G (1 + -(ε * σ) * u ^ 2)⁻¹ u) (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1) (hp : p ^ 2 = σ * r) (hr : r ^ 2 = 3) (hq : q ^ 2 = 2)
    (hw : HasDerivAt w w' t) (hw2 : w t ^ 2 = ε * (1 + (κ * t) ^ 3)) (hw' : 2 * w t * w' = 3 * ε * κ ^ 3 * t ^ 2) (w0 : w t ≠ 0)
    (h1 : 1 + ε * σ * ((1 - r) * w t * (q * p ^ 3)⁻¹) ^ 2 ∈ U) (h2 : 1 + ε * σ * (p * (1 + r) * (1 + κ * t) * (q * w t)⁻¹) ^ 2 ∈ U)
    (h3 : 1 + -(ε * σ) * ((1 - r) * p * (1 + κ * t) * (q * w t)⁻¹) ^ 2 ∈ U)
    (h4 : 1 + -(ε * σ) * (p * (1 + r - 2 * (κ * t)) * (q * w t)⁻¹) ^ 2 ∈ U) :
    HasDerivAt (fun v => ε * σ * (3 * p ^ 3)⁻¹ * F ((1 - r) * w v * (q * p ^ 3)⁻¹) + σ * (2 * p ^ 3)⁻¹ * F (p * (1 + r) * (1 + κ * v) * (q * w v)⁻¹) +
        (6 * p)⁻¹ * G ((1 - r) * p * (1 + κ * v) * (q * w v)⁻¹) + (3 * p)⁻¹ * G (p * (1 + r - 2 * (κ * v)) * (q * w v)⁻¹))
      (-(q * (2 + r) * κ ^ 2 * t * (w t * ((κ * t) ^ 3 + (1 + r) ^ 3))⁻¹)) t := by
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have σ0 : σ ≠ 0 := fun h => by norm_num [h] at hσ
  have p0 : p ≠ 0 := fun h => r0 (by simpa [h, σ0] using hp.symm)
  have q0 : q ≠ 0 := fun h => by norm_num [h] at hq
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have y' : HasDerivAt (fun v => κ * v) (κ * 1) t := (hasDerivAt_id' t).const_mul κ
  have dw := hw.const_mul q
  have qw := mul_ne_zero q0 w0
  obtain ⟨a0, c0, D⟩ := hasDerivAt_cubic_square_root_twenty_first_terms hU hF hε hσ hp hr hq hw hw2 hw' w0 h1 h2
  have d3 := hasDerivAt_quotient_of_mem hU hG ((y'.const_add 1).const_mul ((1 - r) * p)) dw qw h3
  have d4 := hasDerivAt_quotient_of_mem hU hG (((y'.const_mul 2).const_sub (1 + r)).const_mul p) dw qw h4
  refine ((D.fun_add (d3.const_mul _)).fun_add (d4.const_mul _)).congr_deriv ?_
  have e4 : (q * w t) ^ 2 + -(ε * σ) * (p * (1 + r - 2 * (κ * t))) ^ 2 ≠ 0 := by
    have : (q * w t) ^ 2 + -(ε * σ) * (p * (1 + r - 2 * (κ * t))) ^ 2 = (q * w t) ^ 2 * (1 + -(ε * σ) * (p * (1 + r - 2 * (κ * t)) * (q * w t)⁻¹) ^ 2) := by field_simp
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 qw) (ne_of_mem_of_not_mem h4 hU)
  have y1 : 1 + κ * t ≠ 0 := fun h => w0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hw2]; linear_combination ε * ((κ * t) ^ 2 - κ * t + 1) * h))
  clear D d3 d4 h1 h2 h3 h4 hw y' dw
  generalize w t = w at *
  obtain ⟨y, hy⟩ : ∃ y, y = κ * t := ⟨_, rfl⟩
  have hw'' : w' = 3 * ε * κ * y ^ 2 * (2 * w)⁻¹ := by rw [hy]; field_simp; linear_combination hw'
  rw [← hy] at hw2 e4 a0 c0 y1 ⊢
  have f : y ^ 3 + (1 + r) ^ 3 = (y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)) := by linear_combination (y + 1 + r) * hr
  have n3 : (1 - r) * p * (κ * 1) * (q * w) - (1 - r) * p * (1 + y) * (q * w') =
      -(p * q * (1 - r) * ε * κ * (1 + y) * (y + 1 + r) * (y + 1 - r) * (2 * w)⁻¹) := by
    rw [hw'']; field_simp
    linear_combination (-2 * r * κ + 2 * κ) * hw2 + (r * y * ε * κ + r * ε * κ - y * ε * κ - ε * κ) * hr
  have n4 : p * -(2 * (κ * 1)) * (q * w) - p * (1 + r - 2 * y) * (q * w') = p * q * ε * κ * (2 * y ^ 3 - 3 * (1 + r) * y ^ 2 - 4) * (2 * w)⁻¹ := by
    rw [hw'']; field_simp
    linear_combination (-4 * κ) * hw2
  obtain ⟨-, -, f3, f4⟩ := cubic_square_root_twenty_squares hε hσ hp hr hq hw2
  rw [f4] at e4
  have b0 := left_ne_zero_of_mul (right_ne_zero_of_mul e4)
  have S := cubic_square_root_slopes_sum hr a0 b0 c0
  rw [n3, n4, f3, f4, f]
  clear f f3 f4 n3 n4 e4 hw2 hw' hw''
  have T3 : (6 * p)⁻¹ * (-(p * q * (1 - r) * ε * κ * (1 + y) * (y + 1 + r) * (y + 1 - r) * (2 * w)⁻¹) * (2 * ε * ((1 + y) * (y + 1 - r) ^ 2))⁻¹) =
      κ * (2 * q * w)⁻¹ * -((1 - r) * 6⁻¹ * (y + 1 + r) * (y + 1 - r)⁻¹) := by
    generalize y + 1 + r = A at *
    generalize y + 1 - r = B at *
    field_simp
    linear_combination (r * κ - κ) * hq
  have T4 : (3 * p)⁻¹ * (p * q * ε * κ * (2 * y ^ 3 - 3 * (1 + r) * y ^ 2 - 4) * (2 * w)⁻¹ * (2 * ε * ((y + 1 - r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r))))⁻¹) =
      κ * (2 * q * w)⁻¹ * (3⁻¹ * (2 * y ^ 3 - 3 * (1 + r) * y ^ 2 - 4) * ((y + 1 - r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)))⁻¹) := by
    generalize y ^ 2 - (1 + r) * y + (4 + 2 * r) = Q at *
    generalize y + 1 - r = B at *
    field_simp
    linear_combination κ * (y ^ 2 * (2 * y - 3 * (1 + r)) - 4) * hq
  rw [T3, T4]
  have R1 : -(q * (2 + r) * κ ^ 2 * t * (w * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r))))⁻¹) =
      κ * (2 * q * w)⁻¹ * -(4 * (2 + r) * y * ((y + 1 + r) * (y ^ 2 - (1 + r) * y + (4 + 2 * r)))⁻¹) := by
    rw [show q * (2 + r) * κ ^ 2 * t = q * (2 + r) * κ * y by rw [hy]; ring]
    generalize y ^ 2 - (1 + r) * y + (4 + 2 * r) = Q at *
    generalize y + 1 + r = A at *
    field_simp
    linear_combination -(2 * κ * y * (2 + r)) * hq
  rw [R1, ← S]
  ring

end OSR.Toolkit
