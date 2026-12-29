module

public import OSR.HeadSemantics
public import OSR.Toolkit.Hypergeometric2F1
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Terminating real Gauss primitives for balanced binomial pairs

Termination removes the cut for the Gauss argument. The scalar powers retain
exactly the domain prescribed by the real power extension. The same calculation
applies to a general power coordinate and to a literal square, which is smooth
and satisfies Euler's identity even at zero.
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- The integer order lets the power of the normalization ratio split without a sign test. -/
theorem hasDerivAt_real_binomial_pair_terminating_gauss {E : HeadInterpretation ℝ}
    {a b c d q n t u : ℝ} {X : ℝ → ℝ} (p : ℤ)
    (ha : a ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) (hq : n * ((p : ℝ) + q + 1) + 1 = 0)
    (hr : ¬IsNonpositiveInteger n⁻¹)
    (hX : HasDerivAt X u t) (hEuler : t * u = n * X t)
    (hC : (PowerExtension.realWithHeads E).powDefined (c + d * X t) q)
    (hp0 : 0 ≤ p) :
    let A := fun x => a + b * X x
    let C := fun x => c + d * X x
    let z := fun x => -(b * c - a * d) * X x / (a * C x)
    HasDerivAt (fun x => (a ^ p / c ^ (p + 1)) *
      (x * C x ^ (-n⁻¹) * realHypergeometric2F1 n⁻¹ (-(p : ℝ)) (n⁻¹ + 1) (z x)))
      (A t ^ p * C t ^ q) t := by
  let A := fun x => a + b * X x
  let C := fun x => c + d * X x
  let D := b * c - a * d
  let z := fun x => -D * X x / (a * C x)
  let zd := -D * c * u / (a * C t ^ 2)
  let y := fun x => x * C x ^ (-n⁻¹)
  let V := C t ^ (-n⁻¹ - 1)
  let R := n * c * V
  let B := c * A t / (a * C t)
  let K := PowerDerivativeLaws.realWithHeads E
  have hC0 : C t ≠ 0 := K.ne_zero _ _ hC
  have eB : 1 - z t = B := by dsimp only [z, B, D, A, C]; field_simp [show c + d * X t ≠ 0 from hC0]; ring
  have hq' : (p : ℝ) + q + 1 = -n⁻¹ := by
    apply (mul_left_cancel₀ hn)
    rw [mul_neg, mul_inv_cancel₀ hn]
    linear_combination hq
  have dC : HasDerivAt C (d * u) t := (hX.const_mul d).const_add c
  have dz : HasDerivAt z zd t := by
    refine ((hX.const_mul (-D)).fun_div (dC.const_mul a) (mul_ne_zero ha hC0)).congr_deriv ?_
    dsimp only [z, zd, C]
    field_simp [show c + d * X t ≠ 0 from hC0]
    ring
  have hp : (PowerExtension.realWithHeads E).powDefined (C t) (-n⁻¹) :=
    K.defined_of_eq_add_int (p + 1) hC (by push_cast; linear_combination -hq')
  have ep : C t ^ (-n⁻¹) = V * C t := by
    change (PowerExtension.realWithHeads E).pow (C t) (-n⁻¹) =
      (PowerExtension.realWithHeads E).pow (C t) (-n⁻¹ - 1) * C t

    simpa only [zpow_one] using K.pow_eq_pow_mul_zpow (q := -n⁻¹) (p := -n⁻¹ - 1) 1 hC0 (by push_cast; ring)
  have ey : y t = t * V * C t := by dsimp only [y]; rw [ep]; ring
  have dCp := K.hasDerivAt_comp hp dC
  have hcR : n⁻¹ * R = c * V := by dsimp only [R]; field_simp
  have dy : HasDerivAt y (n⁻¹ * R) t := by
    refine ((hasDerivAt_id' t).fun_mul dCp).congr_deriv ?_
    change 1 * C t ^ (-n⁻¹) + t * (-n⁻¹ * V * (d * u)) = _
    rw [ep, hcR]
    have he : t * u * n⁻¹ = X t := by rw [hEuler]; field_simp
    dsimp only [C]
    linear_combination -d * V * he
  have rel : y t * zd = R * z t := by
    rw [ey]
    dsimp only [R, zd, z]
    calc
      _ = (t * u) * (-D * c * V / (a * C t)) := by field_simp [hC0]
      _ = _ := by rw [hEuler]; ring
  have htop : IsNonpositiveInteger (-(p : ℝ)) := by
    refine ⟨p.toNat, ?_⟩
    have hnat : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp0
    rw [hnat]
  obtain ⟨F', h1, h2⟩ := realHypergeometric2F1_deriv (a := -(p : ℝ)) hr (.inr htop)
  have hprod : HasDerivAt (fun v => y v * realHypergeometric2F1 n⁻¹ (-(p : ℝ)) (n⁻¹ + 1) (z v))
      (n⁻¹ * R * (1 - z t) ^ (p : ℝ)) t := by
    simp only [realHypergeometric2F1_symm (-(p : ℝ)) n⁻¹ rfl]
    refine (dy.fun_mul (h1.comp t dz)).congr_deriv ?_
    simp only [Function.comp, neg_neg] at h2 ⊢
    linear_combination F' * rel + R * h2
  refine (hprod.const_mul (a ^ p / c ^ (p + 1))).congr_deriv ?_
  rw [hcR, eB, Real.rpow_intCast]
  have hv : V = C t ^ q * C t ^ p :=
    K.pow_eq_pow_mul_zpow p hC0 (by linear_combination -hq')
  rw [hv]
  dsimp only [B]
  rw [div_zpow, mul_zpow, mul_zpow, zpow_add₀ hc, zpow_one]
  field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hc, zpow_ne_zero _ hC0]
  dsimp only [A, C]
  rw [mul_comm (X t) d]
  exact mul_comm _ _

/-- The domain of a real terminating Gauss function does not depend on its argument. -/
theorem terminating_gauss_domain_real {b z : ℝ} {k : ℤ}
    (hb : ¬IsNonpositiveInteger b) (hk : 0 ≤ k) :
    Hypergeometric2F1Domain (· < 1) b (-(k : ℝ)) (b + 1) z := by
  refine .inr ⟨rfl, hb, .inr ⟨k.toNat, ?_⟩⟩
  rw [show (k.toNat : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk]

/-- An order change by a negation and an integer preserves nonzero-base definedness. -/
theorem real_pow_defined_inv_order {E : HeadInterpretation ℝ} {C r : ℝ}
    (h : (PowerExtension.realWithHeads E).powDefined C r) :
    (PowerExtension.realWithHeads E).powDefined C (-r) := by
  rcases h with h | ⟨h0, k, hk⟩
  · exact .inl h
  · exact .inr ⟨h0, -k, by rw [hk, Int.cast_neg]⟩

end OSR.Toolkit
