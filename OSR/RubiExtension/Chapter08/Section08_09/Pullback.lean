module

public import OSR.Rubi.Chapter08.Section08_09.Lemmas
import Mathlib.Tactic.FieldSimp -- shake: keep (`field_simp`)
import Mathlib.Tactic.Linarith -- shake: keep (`linarith`)
import Mathlib.Tactic.Ring -- shake: keep (`ring`)
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Monomial ProductLog substitution without distributing principal powers -/

namespace OSR.RubiExtension.Lambert

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Section08_09 OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The substitution retains any scaling inside the original power. -/
noncomputable def coordinate (P : PowerExtension I) (W : 𝕜 → 𝕜) (a n τ x : 𝕜) : 𝕜 :=
  τ * W (a * P.pow x n)

/-- The quotient which carries the original local phase or real sign. -/
noncomputable def carrier (P : PowerExtension I) (W : 𝕜 → 𝕜) (a c m n p τ x : 𝕜) : 𝕜 :=
  let w := W (a * P.pow x n)
  let v := coordinate P W a n τ x
  let r := (m + 1) / n
  x * P.pow x m * P.pow (c * w) p / (I.exp (τ * r * v) * P.pow v (p + r))

private theorem product_log_monomial (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {W : 𝕜 → 𝕜} {D : Set 𝕜} (L : ProductLogarithmDerivativeLaws I W D)
    {a n t : 𝕜} (ha : a ≠ 0) (hn : P.powDefined t n) (hD : a * P.pow t n ∈ D) :
    let w := fun v => W (a * P.pow v n)
    HasDerivAt w (n / (t * (1 + w t)) * w t) t := by
  intro w
  have hp := A.ne_zero _ _ hn
  have ht := K.ne_zero _ _ hn
  have hs := L.one_add_ne _ hD
  have h := (L.deriv _ hD (L.ne_zero _ hD (mul_ne_zero ha hp))).comp t
    ((K.hasDerivAt_pow_div hn).const_mul a)
  apply h.congr_deriv
  change w t / (a * P.pow t n * (1 + w t)) * (a * (n * P.pow t n / t)) = _
  field_simp

private theorem scaling_log_derivative {f : 𝕜 → 𝕜} {b ℓ t : 𝕜}
    (hf : HasDerivAt f (ℓ * f t) t) (hb : b * f t ≠ 0) :
    HasLogarithmicDerivativeAsLeftFactorAt (fun v => b * f v) ℓ t :=
  ⟨hb, (hf.const_mul b).congr_deriv (by ring)⟩

private theorem carrier_deriv (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) {W : 𝕜 → 𝕜} {D : Set 𝕜}
    (L : ProductLogarithmDerivativeLaws I W D) {a c m n p τ t : 𝕜}
    (ha : a ≠ 0) (hn₀ : n ≠ 0) (hτ : τ = 1 ∨ τ = -1)
    (hn : P.powDefined t n) (hm : P.powDefined t m) (hD : a * P.pow t n ∈ D)
    (hp : P.powDefined (c * W (a * P.pow t n)) p)
    (hq : P.powDefined (coordinate P W a n τ t) (p + (m + 1) / n)) :
    HasDerivAt (carrier P W a c m n p τ) 0 t := by
  let w := fun v => W (a * P.pow v n)
  let V := coordinate P W a n τ
  let r := (m + 1) / n
  let ℓ := n / (t * (1 + w t))
  have ht := K.ne_zero _ _ hn
  have hs : 1 + w t ≠ 0 := L.one_add_ne _ hD
  have hτ₂ : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> simp
  have hW := product_log_monomial K A L ha hn hD
  have hV : HasLogarithmicDerivativeAsLeftFactorAt V ℓ t :=
    scaling_log_derivative hW (K.ne_zero _ _ hq)
  have hU := (scaling_log_derivative hW (K.ne_zero _ _ hp)).pow K hp (A.ne_zero _ _ hp)
  have hX := HasLogarithmicDerivativeAsLeftFactorAt.id ht
  have hM := hX.pow K hm (A.ne_zero _ _ hm)
  have hQ := hV.pow K hq (A.ne_zero _ _ hq)
  have hE : HasLogarithmicDerivativeAsLeftFactorAt (fun v => I.exp (τ * r * V v))
      (τ * r * (ℓ * V t)) t := by
    refine ⟨C.exp_ne _, ?_⟩
    apply ((C.exp _).comp t (hV.deriv.const_mul (τ * r))).congr_deriv
    ring
  have H := ((hX.mul hM).mul hU).mul (hE.mul hQ).inv
  have hbalance : t⁻¹ + m * t⁻¹ + p * ℓ - (τ * r * (ℓ * V t) + (p + r) * ℓ) = 0 := by
    have e : τ * V t = w t := by
      change τ * (τ * w t) = w t
      rw [← mul_assoc, hτ₂, one_mul]
    calc
      _ = (m + 1) / t - r * ℓ * (1 + τ * V t) := by ring
      _ = 0 := by
        rw [e]
        dsimp [r, ℓ]
        field_simp
        ring
  have h := H.deriv
  change HasDerivAt _ ((t⁻¹ + m * t⁻¹ + p * ℓ + -(τ * r * (ℓ * V t) + (p + r) * ℓ)) * _) t at h
  rw [← sub_eq_add_neg, hbalance, zero_mul] at h
  change HasDerivAt (fun v => carrier P W a c m n p τ v) 0 t
  simpa only [carrier, V, r, div_eq_mul_inv] using h

/-- Both source shapes use the same phase-preserving carrier. The cancelling
shape needs only the first moment and never assumes the second one exists. -/
theorem monomial_pullback (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) {W : 𝕜 → 𝕜} {D : Set 𝕜}
    (L : ProductLogarithmDerivativeLaws I W D) {a c d m n p τ t : 𝕜}
    (cancel : Bool) (ha : a ≠ 0) (hn₀ : n ≠ 0) (hτ : τ = 1 ∨ τ = -1)
    (hn : P.powDefined t n) (hm : P.powDefined t m) (hD : a * P.pow t n ∈ D)
    (hp : P.powDefined (c * W (a * P.pow t n)) p) (hd : cancel = true → d ≠ 0)
    {J S : 𝕜 → 𝕜} :
    let r := (m + 1) / n
    let q := p + r
    let V := coordinate P W a n τ
    let w := fun v => W (a * P.pow v n)
    P.powDefined (V t) q →
    HasDerivAt J (I.exp (τ * r * V t) * P.pow (V t) (q - 1)) (V t) →
    (cancel = false → HasDerivAt S (I.exp (τ * r * V t) * P.pow (V t) q) (V t)) →
    HasDerivAt (fun v => carrier P W a c m n p τ v *
      (if cancel then J (V v) / (n * d) else (J (V v) + τ * S (V v)) / n))
      (if cancel then P.pow t m * P.pow (c * w t) p / (d * (1 + w t))
        else P.pow t m * P.pow (c * w t) p) t := by
  intro r q V w hq hJ hS
  have hM := carrier_deriv K A C L ha hn₀ hτ hn hm hD hp hq
  have hW := product_log_monomial K A L ha hn hD
  have hV : HasDerivAt V (n / (t * (1 + w t)) * V t) t :=
    (hW.const_mul τ).congr_deriv (by unfold V coordinate; ring)
  have ht := K.ne_zero _ _ hn
  have hv := K.ne_zero _ _ hq
  have hQ := A.ne_zero _ _ hq
  have hE := C.exp_ne (τ * r * V t)
  have hs : 1 + w t ≠ 0 := L.one_add_ne _ hD
  have e : τ * V t = w t := by
    change τ * (τ * w t) = w t
    rcases hτ with e | e <;> rw [e] <;> simp
  have hshift : P.pow (V t) (q - 1) = P.pow (V t) q * (V t)⁻¹ := by
    rw [K.pow_eq_pow_mul_zpow (-1) hv (show q - 1 = q + ((-1 : ℤ) : 𝕜) by simp [sub_eq_add_neg]),
      zpow_neg_one]
  have hC : carrier P W a c m n p τ t = t * P.pow t m * P.pow (c * w t) p /
      (I.exp (τ * r * V t) * P.pow (V t) q) := rfl
  cases cancel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := hM.fun_mul (((hJ.comp t hV).fun_add ((hS rfl).comp t hV |>.const_mul τ)).div_const n)
    apply h.congr_deriv
    simp only [zero_mul, zero_add, hC, hshift]
    field_simp [ht, hn₀, hs, hQ, hE, hv]
    linear_combination (P.pow t m * P.pow (c * w t) p) * e
  · simp only [↓reduceIte]
    have h := hM.fun_mul ((hJ.comp t hV).div_const (n * d))
    apply h.congr_deriv
    simp only [zero_mul, zero_add, hC, hshift]
    field_simp [ht, hn₀, hs, hQ, hE, hv, hd rfl]

/-- The two monomial source shapes on a signed chart over `ℝ`. -/
theorem monomial_pullback_holds_real
    {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.productLog])
    {a c d m n p τ t : ℝ} (cancel : Bool) (ha : a ≠ 0) (hn₀ : n ≠ 0)
    (hτ : τ = 1 ∨ τ = -1) (hd : cancel = true → d ≠ 0) {J S : ℝ → ℝ} :
    let P := PowerExtension.realWithHeads E
    let W := Heads.realProductLog
    let w := fun v => W (a * P.pow v n)
    let V := coordinate P W a n τ
    let r := (m + 1) / n
    let q := p + r
    P.powDefined t n → P.powDefined t m → P.powDefined (c * w t) p →
    (-Real.exp (-1) < a * P.pow t n) → (0 < V t) →
    HasDerivAt J (Real.exp (τ * r * V t) * P.pow (V t) (q - 1)) (V t) →
    (cancel = false → HasDerivAt S (Real.exp (τ * r * V t) * P.pow (V t) q) (V t)) →
    HasDerivAt (fun v => carrier P W a c m n p τ v *
      (if cancel then J (V v) / (n * d) else (J (V v) + τ * S (V v)) / n))
      (if cancel then P.pow t m * P.pow (c * w t) p / (d * (1 + w t))
        else P.pow t m * P.pow (c * w t) p) t := by
  intro P W w V r q hn hm hp hD hv hJ hS
  exact monomial_pullback (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (TrigAndExpLaws.realWithHeads E) (ProductLogarithmDerivativeLaws.real hE)
    cancel ha hn₀ hτ hn hm hD hp hd (.inl hv) hJ hS

/-- The two monomial source shapes on a signed chart over `ℂ`. -/
theorem monomial_pullback_holds_complex
    {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.productLog])
    {a c d m n p τ t : ℂ} (cancel : Bool) (ha : a ≠ 0) (hn₀ : n ≠ 0)
    (hτ : τ = 1 ∨ τ = -1) (hd : cancel = true → d ≠ 0) {J S : ℂ → ℂ} :
    let P := PowerExtension.complexWithHeads E
    let W := Heads.complexProductLog
    let w := fun v => W (a * P.pow v n)
    let V := coordinate P W a n τ
    let r := (m + 1) / n
    let q := p + r
    P.powDefined t n → P.powDefined t m → P.powDefined (c * w t) p →
    (a * P.pow t n ∈ Heads.productLogPlane) → (V t ∈ Complex.slitPlane) →
    HasDerivAt J (Complex.exp (τ * r * V t) * P.pow (V t) (q - 1)) (V t) →
    (cancel = false → HasDerivAt S (Complex.exp (τ * r * V t) * P.pow (V t) q) (V t)) →
    HasDerivAt (fun v => carrier P W a c m n p τ v *
      (if cancel then J (V v) / (n * d) else (J (V v) + τ * S (V v)) / n))
      (if cancel then P.pow t m * P.pow (c * w t) p / (d * (1 + w t))
        else P.pow t m * P.pow (c * w t) p) t := by
  intro P W w V r q hn hm hp hD hv hJ hS
  exact monomial_pullback (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (TrigAndExpLaws.complexWithHeads E) (ProductLogarithmDerivativeLaws.complex hE)
    cancel ha hn₀ hτ hn hm hD hp hd (.inl hv) hJ hS

/-- The real positive-coordinate charts cover every nonzero value. -/
theorem signed_real_coverage {w : ℝ} (hw : w ≠ 0) : 0 < w ∨ 0 < -w := by
  rcases lt_or_gt_of_ne hw with h | h
  · exact .inr (neg_pos.mpr h)
  · exact .inl h

/-- One orientation of a nonzero complex coordinate is always off the log cut. -/
theorem signed_complex_coverage {w : ℂ} (hw : w ≠ 0) :
    w ∈ Complex.slitPlane ∨ -w ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
  by_cases hi : w.im = 0
  · have hr : w.re ≠ 0 := fun h => hw (Complex.ext (by simpa using h) (by simpa using hi))
    rcases lt_or_gt_of_ne hr with h | h
    · exact .inr (.inl (neg_pos.mpr h))
    · exact .inl (.inl h)
  · exact .inl (.inr hi)

/-- `Arg` and nonvanishing express the written complex chart without real or
imaginary part selectors. -/
theorem slit_plane_iff_arg_guard {z : ℂ} :
    z ∈ Complex.slitPlane ↔ z ≠ 0 ∧ |z.arg| < Real.pi := by
  rw [Complex.mem_slitPlane_iff_arg, abs_lt]
  exact ⟨fun ⟨h, h₀⟩ => ⟨h₀, Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) h⟩,
    fun ⟨h₀, _, h⟩ => ⟨h.ne, h₀⟩⟩

/-- The ProductLog cut is the translated logarithm cut. -/
theorem product_log_plane_iff_slit_plane {z : ℂ} :
    z ∈ Heads.productLogPlane ↔ z + (Real.exp (-1) : ℂ) ∈ Complex.slitPlane := by
  change -Real.exp (-1) < z.re ∨ z.im ≠ 0 ↔ _
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  rw [← neg_lt_iff_pos_add]

end OSR.RubiExtension.Lambert
