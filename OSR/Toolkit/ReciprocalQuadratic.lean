module

public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.FactorSlope
import OSR.Toolkit.ReciprocalRoots
import OSR.Toolkit.SlitRoots

@[expose] public section

/-! # The substitution `y = 1/x` in powers of `d + e x²`

`d + e x² = x² (e + d y²)`, so `√(d + e x²) / (x √(e + d/x²))` and `√(x²) / x` are locally constant with the
square 1. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem HasLogarithmicDerivativeAt.root [CharZero 𝕜] (L : InterpretationLaws I P) {f : 𝕜 → 𝕜} {l t : 𝕜} (hf : HasLogarithmicDerivativeAt f l t)
    (hr : I.rootDefined (f t) 2) : HasLogarithmicDerivativeAt (fun v => I.root (f v) 2) (2⁻¹ * l) t :=
  (hf.pow L (L.root_pow _ _ hr hf.1)).congr
    ((hf.2.continuousAt.eventually_ne hf.1).mono fun _ hv => (L.pow_half _ hv).symm)

theorem zpow_two_mul_add_two {t : 𝕜} (t0 : t ≠ 0) (k : ℤ) : t ^ (2 * k + 2) = (t ^ k) ^ 2 * t ^ 2 := by
  have h : 2 * k + 2 = k + k + 1 + 1 := by ring
  rw [h, zpow_add_one₀ t0, zpow_add_one₀ t0, zpow_add₀ t0]
  ring

theorem zpow_odd_cube {t : 𝕜} (t0 : t ≠ 0) (k : ℤ) : t ^ (2 * k + 1) = (t ^ (k - 1)) ^ 2 * t ^ 3 := by
  have h : 2 * k + 1 = k - 1 + (k - 1) + 1 + 1 + 1 := by ring
  rw [h, zpow_add_one₀ t0, zpow_add_one₀ t0, zpow_add_one₀ t0, zpow_add₀ t0]
  ring

/-- `u^(j + 1/2) = u^j √u`. -/
theorem InterpretationLaws.pow_int_half (L : InterpretationLaws I P) {u m : 𝕜} {j : ℤ} (hm : m = j + 2⁻¹) (h : SquareRootDefinedAndNonzero I u) :
    P.powDefined u m ∧ I.root u 2 ≠ 0 ∧ P.pow u m = u ^ j * I.root u 2 := by
  refine ⟨L.root_pow _ _ h.1 h.2, fun h0 => h.2 (by rw [← L.root_sq _ h.1, h0]; ring), ?_⟩
  rw [hm, (L.alg.add u j 2⁻¹ (L.pow.int_defined _ _ h.2) (L.root_pow _ _ h.1 h.2)).2, L.pow.pow_int, L.pow_half _ h.2]

theorem hasLogarithmicDerivativeAt_id {t : 𝕜} (t0 : t ≠ 0) : HasLogarithmicDerivativeAt (fun v => v) t⁻¹ t :=
  ⟨t0, (hasDerivAt_id' t).congr_deriv (by field_simp)⟩

/-- `√(d + e x²) / (x √(e + d/x²))` is locally constant. -/
theorem InterpretationLaws.hasDerivAt_root_div_mul_reciprocal_root_eq_zero [CharZero 𝕜] (L : InterpretationLaws I P) {d e t : 𝕜} (t0 : t ≠ 0)
    (hU : SquareRootDefinedAndNonzero I (d + e * t ^ 2)) (hE : SquareRootDefinedAndNonzero I (e + d * (t ^ 2)⁻¹)) :
    HasDerivAt (fun v => -1 * I.root (d + e * v ^ 2) 2 * (v * I.root (e + d * (v ^ 2)⁻¹) 2)⁻¹) 0 t := by
  have hs := (hasDerivAt_pow 2 t)
  have sU : HasLogarithmicDerivativeAt (fun v => d + e * v ^ 2) (2 * e * t * (d + e * t ^ 2)⁻¹) t :=
    ⟨hU.2, ((hs.const_mul e).const_add d).congr_deriv (by have := hU.2; simp; field_simp)⟩
  have e1 : e + d * (t ^ 2)⁻¹ = (d + e * t ^ 2) * (t ^ 2)⁻¹ := by field_simp; ring
  have sE : HasLogarithmicDerivativeAt (fun v => e + d * (v ^ 2)⁻¹) (-(2 * d * t⁻¹ * (d + e * t ^ 2)⁻¹)) t :=
    ⟨hE.2, (((hs.fun_inv (pow_ne_zero 2 t0)).const_mul d).const_add e).congr_deriv (by
      have := hU.2; beta_reduce; rw [e1]; generalize d + e * t ^ 2 = w at *; simp; field_simp)⟩
  refine (((HasLogarithmicDerivativeAt.const (neg_ne_zero.2 one_ne_zero) t).mul (sU.root L hU.1)).mul
    ((hasLogarithmicDerivativeAt_id t0).mul (sE.root L hE.1)).inv).hasDerivAt_zero ?_
  have h2 := hU.2
  generalize hw : d + e * t ^ 2 = w at *
  have h3 : d = w - e * t ^ 2 := by rw [← hw]; ring
  rw [h3]
  field_simp
  ring

/-- `√(x²) / x` is locally constant. -/
theorem InterpretationLaws.hasDerivAt_root_sq_div_self_eq_zero [CharZero 𝕜] (L : InterpretationLaws I P) {t : 𝕜} (t0 : t ≠ 0) (hs : I.rootDefined (t ^ 2) 2) :
    HasDerivAt (fun v => -1 * I.root (v ^ 2) 2 * v⁻¹) 0 t := by
  have sS : HasLogarithmicDerivativeAt (fun v : 𝕜 => v ^ 2) (2 * t⁻¹) t :=
    ⟨pow_ne_zero 2 t0, (hasDerivAt_pow 2 t).congr_deriv (by simp; field_simp)⟩
  exact (((HasLogarithmicDerivativeAt.const (neg_ne_zero.2 one_ne_zero) t).mul (sS.root L hs)).mul (hasLogarithmicDerivativeAt_id t0).inv).hasDerivAt_zero
    (by field_simp; ring)

/-- `√(d + e s) = √(e + d/s) √s` for `e > 0 > d`; the roots have values where the first one has one. -/
def RootReciprocal (I : FieldInterpretation 𝕜) : Prop := ∀ d e s : 𝕜, I.lt 0 e → I.lt d 0 → SquareRootDefinedAndNonzero I (d + e * s) →
  SquareRootDefinedAndNonzero I s ∧ SquareRootDefinedAndNonzero I (e + d * s⁻¹) ∧ I.root (d + e * s) 2 = I.root (e + d * s⁻¹) 2 * I.root s 2

theorem RootReciprocal.real (E : HeadInterpretation ℝ) : RootReciprocal (FieldInterpretation.real.withHeadInterpretation E) := by
  intro d e s he hd hU
  have he : 0 < e := he
  have hd : d < 0 := hd
  rw [squareRootDefinedAndNonzero_real_iff_pos] at hU
  rw [squareRootDefinedAndNonzero_real_iff_pos, squareRootDefinedAndNonzero_real_iff_pos]
  have hs : 0 < s := by
    by_contra h
    nlinarith [mul_nonneg he.le (neg_nonneg.2 (not_lt.1 h))]
  have h : d + e * s = (e + d * s⁻¹) * s := by field_simp; ring
  have h1 : 0 < e + d * s⁻¹ := (mul_pos_iff_of_pos_right hs).1 (h ▸ hU)
  refine ⟨hs, h1, ?_⟩
  change √(d + e * s) = √(e + d * s⁻¹) * √s
  rw [h, Real.sqrt_mul h1.le]

theorem RootReciprocal.complex (E : HeadInterpretation ℂ) : RootReciprocal (FieldInterpretation.complex.withHeadInterpretation E) := by
  intro d e s he hd hU
  have L := InterpretationLaws.complexWithHeads E
  have e1 : 0 < e.re := he.2.2
  have e2 : e.im = 0 := he.2.1
  have d1 : d.re < 0 := hd.2.2
  have d2 : d.im = 0 := hd.1
  have he' : e = (e.re : ℂ) := Complex.ext rfl (by simpa using e2)
  have hd' : d = (d.re : ℂ) := Complex.ext rfl (by simpa using d2)
  have e0 : e ≠ 0 := by rw [he']; exact_mod_cast e1.ne'
  have hs : SquareRootDefinedAndNonzero (FieldInterpretation.complex.withHeadInterpretation E) s := by
    rw [squareRootDefinedAndNonzero_complex_iff_mem_slitPlane] at hU ⊢
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have h1 : d + e * s = ((d.re + e.re * s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [e2, d2, h.2]
    rw [h1, Complex.ofReal_mem_slitPlane] at hU
    nlinarith [mul_nonneg e1.le (neg_nonneg.2 h.1)]
  have s0 := hs.2
  have scale : ∀ u : ℂ, u ∈ Complex.slitPlane ↔ e * u ∈ Complex.slitPlane := fun u => by
    rw [he', Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_pos_iff_of_pos_left e1, mul_ne_zero_iff]
    simp [e1.ne']
  have root : ∀ u : ℂ, u ∈ Complex.slitPlane → (FieldInterpretation.complex.withHeadInterpretation E).root (e * u) 2 =
      (FieldInterpretation.complex.withHeadInterpretation E).root e 2 * (FieldInterpretation.complex.withHeadInterpretation E).root u 2 := fun u hu => by
    have hu' := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E).2 hu
    have hv := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E).2 ((scale u).1 hu)
    have h1 := (L.alg.mul_base e u 2⁻¹ (.inr he) (L.root_pow _ _ hv.1 hv.2) (L.root_pow _ _ hu'.1 hu'.2)).2
    rwa [L.pow_half _ hv.2, L.pow_half _ e0, L.pow_half _ hu'.2] at h1
  have hδ : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (-d * e⁻¹) := by
    rw [he', hd', ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    exact ⟨rfl, Complex.ofReal_im _, by simpa using mul_pos (neg_pos.2 d1) (inv_pos.2 e1)⟩
  have h1 : d + e * s = e * (s - -d * e⁻¹) := by field_simp; ring
  have h2 : e + d * s⁻¹ = e * (1 - -d * e⁻¹ * s⁻¹) := by field_simp; ring
  rw [squareRootDefinedAndNonzero_complex_iff_mem_slitPlane, h1, ← scale] at hU
  obtain ⟨h3, h4⟩ := SqrtOneSubDivLaw.complex E s _ hδ hs (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 hU)
  rw [squareRootDefinedAndNonzero_complex_iff_mem_slitPlane] at h3
  refine ⟨hs, squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (h2 ▸ (scale _).1 h3), ?_⟩
  rw [h1, h2, root _ hU, root _ h3, h4, mul_assoc, mul_assoc, inv_mul_cancel₀ ((ReciprocalRoots.complex E).ne s hs), mul_one]

end OSR.Toolkit
