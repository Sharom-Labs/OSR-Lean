module

public import OSR.Toolkit.HalfAnglePairs

@[expose] public section

/-! # The half angles of the inverse hyperbolic cosine, the arccosine, and the arcsine. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-! ### The five functions -/

section arcs

variable {c d t : 𝕜}

theorem hasDerivAt_const_add_const_mul_sq (c d t : 𝕜) : HasDerivAt (fun v => c + d * v ^ 2) (2 * d * t) t :=
  (((hasDerivAt_pow 2 t).const_mul d).const_add c).congr_deriv (by push_cast; ring)

theorem hasDerivAt_comp_half {F F' : 𝕜 → 𝕜} {θ : 𝕜 → 𝕜} {θ' : 𝕜} (hF : ∀ u, HasDerivAt F (F' u) u)
    (h : HasDerivAt θ θ' t) :
    HasDerivAt (fun v => F (θ v * 2⁻¹)) (F' (θ t * 2⁻¹) * (θ' * 2⁻¹)) t :=
  (hF _).comp t (h.mul_const _)

/-- Doubling the half angle. -/
theorem HalfPowerDerivativeLaws.cosh_sinh_cos_sin_eq_half_angle (C : HalfPowerDerivativeLaws I P) (u : 𝕜) :
    (I.fn .cosh u = 1 + 2 * I.fn .sinh (u * 2⁻¹) ^ 2 ∧
      I.fn .sinh u = 2 * (I.fn .sinh (u * 2⁻¹) * I.fn .cosh (u * 2⁻¹))) ∧
    I.cos u = 1 - 2 * I.sin (u * 2⁻¹) ^ 2 ∧
      I.sin u = 2 * (I.sin (u * 2⁻¹) * I.cos (u * 2⁻¹)) := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have h3 : u = 2 * (u * 2⁻¹) := by field_simp
  have h4 : u = u * 2⁻¹ + u * 2⁻¹ := by field_simp; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have e := C.fn.exp_ne (u * 2⁻¹)
    rw [C.fn.cosh_exp, C.fn.sinh_exp]
    nth_rw 1 2 [h4]
    rw [C.fn.exp_add]
    generalize I.exp (u * 2⁻¹) = w at *
    field_simp
    ring
  · have e := C.fn.exp_ne (u * 2⁻¹)
    rw [C.fn.sinh_exp, C.fn.cosh_exp, C.fn.sinh_exp]
    nth_rw 1 2 [h4]
    rw [C.fn.exp_add]
    generalize I.exp (u * 2⁻¹) = w at *
    field_simp
    ring
  · nth_rw 1 [h3]; exact C.fn.cos_two _
  · nth_rw 1 [h3]; rw [C.fn.sin_two]; ring

/-- `θ = arccosh (c + d x²)`: the derivative, `sinh θ`, and `cosh θ`. -/
theorem HalfPowerDerivativeLaws.eventually_hasDerivAt_arccosh_add_mul_sq (C : HalfPowerDerivativeLaws I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c + d * v ^ 2)) : ∀ᶠ v in 𝓝 t,
      I.fn .sinh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹) *
        I.fn .cosh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹) ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arccosh (c + d * v ^ 2)) (1 * d * v *
        (I.fn .sinh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹) *
          I.fn .cosh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹))⁻¹) v := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  filter_upwards [h.eventually_nhds, eventually_ne_nhds ht] with v hv hv0
  have hs := hasDerivAt_const_add_const_mul_sq c d v
  have h3 := C.ch.ne _ _ v hv hs (by simp [h2, hd, hv0])
  have h4 := hv.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := C.ch.root _ h4
  have h5 := (C.ch.arccosh _ h4 h3).comp v hs
  rw [← mul_inv, ← C.chv.sinh_arccosh _ h4, (C.cosh_sinh_cos_sin_eq_half_angle _).1.2] at h5
  have h6 : I.fn .sinh (I.fn .arccosh (c + d * v ^ 2)) ≠ 0 := by
    rw [C.chv.sinh_arccosh _ h4]
    exact mul_ne_zero (C.inv.root_ne_zero r1 h3) (C.inv.root_ne_zero r2 r3)
  rw [(C.cosh_sinh_cos_sin_eq_half_angle _).1.2] at h6
  have h7 := right_ne_zero_of_mul h6
  refine ⟨h7, h5.congr_deriv ?_⟩
  field_simp

/-- `θ = arccosh (1 + d x²)`. -/
theorem HalfPowerDerivativeLaws.halfAnglePairLaws_arccosh_one_add (C : HalfPowerDerivativeLaws I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (1 + d * v ^ 2)) :
    HalfAnglePairLaws I 2⁻¹ 1 2⁻¹ d t (fun v => I.fn .arccosh (1 + d * v ^ 2))
      (fun v => I.fn .sinh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.fn .cosh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have h1 := C.eventually_hasDerivAt_arccosh_add_mul_sq ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.fn .sinh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹) ^ 2 = 2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.chv.cosh_arccosh _ hv
      rw [(C.cosh_sinh_cos_sin_eq_half_angle _).1.1] at this
      linear_combination 2⁻¹ * this - (I.fn .sinh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹) ^ 2) *
        C.fn.half
  refine ⟨ht, hd, inv_ne_zero h2, n1, n2, hn, h1.mono fun _ h => h.2,
    (hasDerivAt_comp_half C.fn.sinh d0).congr_deriv ?_, (hasDerivAt_comp_half C.fn.cosh d0).congr_deriv (by ring)⟩
  have h3 := hn.self_of_nhds
  generalize I.fn .sinh (I.fn .arccosh (1 + d * t ^ 2) * 2⁻¹) = r at *
  generalize I.fn .cosh (I.fn .arccosh (1 + d * t ^ 2) * 2⁻¹) = w at *
  field_simp at h3 ⊢
  linear_combination -h3

/-- `θ = arccosh (-1 + d x²)`. -/
theorem HalfPowerDerivativeLaws.halfAnglePairLaws_arccosh_neg_one_add (C : HalfPowerDerivativeLaws I P) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (-1 + d * v ^ 2)) :
    HalfAnglePairLaws I 2⁻¹ 1 2⁻¹ d t (fun v => I.fn .arccosh (-1 + d * v ^ 2))
      (fun v => I.fn .cosh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.fn .sinh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have ht : t ≠ 0 := by
    rintro rfl
    exact C.neg_one (by simpa using h.self_of_nhds)
  have h1 := C.eventually_hasDerivAt_arccosh_add_mul_sq ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.fn .cosh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹) ^ 2 = 2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.chv.cosh_arccosh _ hv
      rw [(C.cosh_sinh_cos_sin_eq_half_angle _).1.1] at this
      rw [C.fn.hsq]
      linear_combination 2⁻¹ * this -
        (1 + (I.fn .sinh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹) ^ 2)) *
        C.fn.half
  refine ⟨ht, hd, inv_ne_zero h2, n2, n1, hn, h1.mono fun _ h => ?_,
    (hasDerivAt_comp_half C.fn.cosh d0).congr_deriv ?_, (hasDerivAt_comp_half C.fn.sinh d0).congr_deriv ?_⟩
  · rw [mul_comm (I.fn .cosh _)]; exact h.2
  · have h3 := hn.self_of_nhds
    generalize I.fn .sinh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.fn .cosh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp at h3 ⊢
    linear_combination -h3
  · generalize I.fn .sinh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.fn .cosh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp

/-- `θ = arccos (c + d x²)`: the derivative. -/
theorem HalfPowerDerivativeLaws.eventually_hasDerivAt_arccos_add_mul_sq (C : HalfPowerDerivativeLaws I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (c + d * v ^ 2)) : ∀ᶠ v in 𝓝 t,
      I.sin (I.fn .arccos (c + d * v ^ 2) * 2⁻¹) * I.cos (I.fn .arccos (c + d * v ^ 2) * 2⁻¹) ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arccos (c + d * v ^ 2)) (-1 * d * v *
        (I.sin (I.fn .arccos (c + d * v ^ 2) * 2⁻¹) *
          I.cos (I.fn .arccos (c + d * v ^ 2) * 2⁻¹))⁻¹) v := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  filter_upwards [h.eventually_nhds, eventually_ne_nhds ht] with v hv hv0
  have hs := hasDerivAt_const_add_const_mul_sq c d v
  have h4 := hv.self_of_nhds
  have h4' := (C.inv.arccos_iff _).1 h4
  have h3 := C.inv.arcsin_ne _ _ v (hv.mono fun _ h => (C.inv.arccos_iff _).1 h) hs
    (by simp [h2, hd, hv0])
  have h5 := (C.inv.arccos _ h4' h3).comp v hs
  rw [← C.val.sin_arccos _ h4, (C.cosh_sinh_cos_sin_eq_half_angle _).2.2] at h5
  have h6 : I.sin (I.fn .arccos (c + d * v ^ 2)) ≠ 0 := by
    rw [C.val.sin_arccos _ h4]
    exact C.inv.root_ne_zero (C.inv.arcsin_root _ h4') h3
  rw [(C.cosh_sinh_cos_sin_eq_half_angle _).2.2] at h6
  have h7 := right_ne_zero_of_mul h6
  refine ⟨h7, h5.congr_deriv ?_⟩
  field_simp

/-- `θ = arccos (1 + d x²)`. -/
theorem HalfPowerDerivativeLaws.halfAnglePairLaws_arccos_one_add (C : HalfPowerDerivativeLaws I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (1 + d * v ^ 2)) :
    HalfAnglePairLaws I (-2⁻¹) (-1) (-2⁻¹) d t (fun v => I.fn .arccos (1 + d * v ^ 2))
      (fun v => I.sin (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.cos (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have h1 := C.eventually_hasDerivAt_arccos_add_mul_sq ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.sin (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹) ^ 2 = -2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.val.cos_arccos _ hv
      rw [(C.cosh_sinh_cos_sin_eq_half_angle _).2.1] at this
      linear_combination -2⁻¹ * this - (I.sin (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹) ^ 2) *
        C.fn.half
  refine ⟨ht, hd, neg_ne_zero.2 (inv_ne_zero h2), n1, n2, hn, h1.mono fun _ h => h.2,
    (hasDerivAt_comp_half C.fn.sin d0).congr_deriv ?_, (hasDerivAt_comp_half C.fn.cos d0).congr_deriv (by ring)⟩
  have h3 := hn.self_of_nhds
  generalize I.sin (I.fn .arccos (1 + d * t ^ 2) * 2⁻¹) = r at *
  generalize I.cos (I.fn .arccos (1 + d * t ^ 2) * 2⁻¹) = w at *
  field_simp at h3 ⊢
  linear_combination -h3

/-- `θ = arccos (-1 + d x²)`. -/
theorem HalfPowerDerivativeLaws.halfAnglePairLaws_arccos_neg_one_add (C : HalfPowerDerivativeLaws I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (-1 + d * v ^ 2)) :
    HalfAnglePairLaws I 2⁻¹ (-1) 2⁻¹ d t (fun v => I.fn .arccos (-1 + d * v ^ 2))
      (fun v => I.cos (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.sin (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have h1 := C.eventually_hasDerivAt_arccos_add_mul_sq ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.cos (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹) ^ 2 = 2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.val.cos_arccos _ hv
      have h3 := C.fn.sq (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹)
      rw [(C.cosh_sinh_cos_sin_eq_half_angle _).2.1] at this
      linear_combination 2⁻¹ * this + h3 - (1 - (I.sin (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹) ^ 2)) *
        C.fn.half
  refine ⟨ht, hd, inv_ne_zero h2, n2, n1, hn, h1.mono fun _ h => ?_,
    (hasDerivAt_comp_half C.fn.cos d0).congr_deriv ?_, (hasDerivAt_comp_half C.fn.sin d0).congr_deriv ?_⟩
  · rw [mul_comm (I.cos _)]; exact h.2
  · have h3 := hn.self_of_nhds
    generalize I.sin (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.cos (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp at h3 ⊢
    linear_combination -h3
  · generalize I.sin (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.cos (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp

/-- `θ = arcsin (c + d x²)` with `c² = 1`. -/
theorem HalfPowerDerivativeLaws.halfAnglePairLaws_arcsin_of_sq_eq_one (C : HalfPowerDerivativeLaws I P) (ht : t ≠ 0) (hd : d ≠ 0) (hc : c ^ 2 = 1)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (c + d * v ^ 2)) :
    HalfAnglePairLaws I (-c) 2 (c * 2⁻¹) d t (fun v => I.fn .arcsin (c + d * v ^ 2))
      (fun v => I.cos (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) +
        -(c * I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹)))
      (fun v => I.cos (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) +
        c * I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hpq : ∀ θ : 𝕜, (I.cos (θ * 2⁻¹) + -(c * I.sin (θ * 2⁻¹))) *
      (I.cos (θ * 2⁻¹) + c * I.sin (θ * 2⁻¹)) = I.cos θ := fun θ => by
    linear_combination -(C.cosh_sinh_cos_sin_eq_half_angle θ).2.1 + C.fn.sq (θ * 2⁻¹) - I.sin (θ * 2⁻¹) ^ 2 * hc
  have h1 : ∀ᶠ v in 𝓝 t, I.cos (I.fn .arcsin (c + d * v ^ 2)) ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arcsin (c + d * v ^ 2))
        (2 * d * v * (I.cos (I.fn .arcsin (c + d * v ^ 2)))⁻¹) v := by
    filter_upwards [h.eventually_nhds, eventually_ne_nhds ht] with v hv hv0
    have hs := hasDerivAt_const_add_const_mul_sq c d v
    have h4 := hv.self_of_nhds
    have h3 := C.inv.arcsin_ne _ _ v hv hs (by simp [h2, hd, hv0])
    have h5 := (C.inv.arcsin _ h4 h3).comp v hs
    rw [C.val.cos_arcsin _ h4]
    exact ⟨C.inv.root_ne_zero (C.inv.arcsin_root _ h4) h3, h5.congr_deriv (by ring)⟩
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have hn : ∀ᶠ v in 𝓝 t, (I.cos (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) +
      -(c * I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹))) ^ 2 = -c * d * v ^ 2 :=
    h.mono fun v hv => by
      have h3 := C.val.sin_arcsin _ hv
      rw [(C.cosh_sinh_cos_sin_eq_half_angle _).2.2] at h3
      linear_combination C.fn.sq (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) - c * h3 +
        (I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) ^ 2 - 1) * hc
  have h3 := hn.self_of_nhds
  have h4 := hpq (I.fn .arcsin (c + d * t ^ 2))
  have h5 := n0
  rw [← h4] at h5
  have n1 := left_ne_zero_of_mul h5
  have n2 := right_ne_zero_of_mul h5
  have dc := hasDerivAt_comp_half C.fn.cos d0
  have ds := hasDerivAt_comp_half C.fn.sin d0
  refine ⟨ht, hd, neg_ne_zero.2 hc0, n1, n2, hn, h1.mono fun v h => by rw [hpq]; exact h.2,
    (dc.fun_add (ds.const_mul c).fun_neg).congr_deriv ?_,
    (dc.fun_add (ds.const_mul c)).congr_deriv ?_⟩
  all_goals
    rw [← h4]
    generalize I.sin (I.fn .arcsin (c + d * t ^ 2) * 2⁻¹) = s at *
    generalize I.cos (I.fn .arcsin (c + d * t ^ 2) * 2⁻¹) = k at *
  · have h6 : (k + -(c * s)) * t⁻¹ = -(c * d * t) * (k + -(c * s))⁻¹ := by
      field_simp; linear_combination h3
    rw [h6]
    have h7 : -s * (2 * d * t * ((k + -(c * s)) * (k + c * s))⁻¹ * 2⁻¹) +
        -(c * (k * (2 * d * t * ((k + -(c * s)) * (k + c * s))⁻¹ * 2⁻¹))) =
        -((c * k + s) * (k + c * s)⁻¹) * (d * t * (k + -(c * s))⁻¹) := by
      rw [mul_inv]; field_simp; ring
    have h8 : (c * k + s) * (k + c * s)⁻¹ = c := by
      rw [← div_eq_mul_inv, div_eq_iff n2]; linear_combination -s * hc
    rw [h7, h8]; ring
  · rw [mul_inv]
    have h8 : -s + c * k = c * (k + -(c * s)) := by linear_combination s * hc
    linear_combination (d * t * ((k + -(c * s))⁻¹ * (k + c * s)⁻¹) * (2 * 2⁻¹)) * h8

end arcs

/-! ### The square roots in the results -/

theorem HalfPowerDerivativeLaws.roots_eq_half_arccosh (C : HalfPowerDerivativeLaws I P) {y r₁ r₂ : 𝕜} (h : I.fnDefined .arccosh y)
    (h1 : r₁ = -1 + y) (h2 : r₂ = 1 + y) :
    I.rootDefined r₁ 2 ∧ I.rootDefined r₂ 2 ∧
      I.root r₁ 2 = I.root 2 2 * I.fn .sinh (I.fn .arccosh y * 2⁻¹) ∧
      I.root r₂ 2 = I.root 2 2 * I.fn .cosh (I.fn .arccosh y * 2⁻¹) ∧
      I.root r₁ 2 * I.root r₂ 2 = 2 * (I.fn .sinh (I.fn .arccosh y * 2⁻¹) *
        I.fn .cosh (I.fn .arccosh y * 2⁻¹)) := by
  subst h1 h2
  obtain ⟨h1, h2, -⟩ := C.ch.root _ h
  obtain ⟨h3, h4⟩ := C.arccosh_half _ h
  exact ⟨h1, h2, h3, h4, by rw [← C.chv.sinh_arccosh _ h, (C.cosh_sinh_cos_sin_eq_half_angle _).1.2]⟩

theorem HalfPowerDerivativeLaws.roots_eq_half_arccos (C : HalfPowerDerivativeLaws I P) {y r₁ r₂ r₃ : 𝕜} (h : I.fnDefined .arccos y)
    (h1 : r₁ = 1 - y) (h2 : r₂ = 1 + y) (h3 : r₃ = 1 - y ^ 2) :
    (I.rootDefined r₁ 2 ∧ I.rootDefined r₂ 2 ∧ I.rootDefined r₃ 2) ∧
      I.root r₁ 2 = I.root 2 2 * I.sin (I.fn .arccos y * 2⁻¹) ∧
      I.root r₂ 2 = I.root 2 2 * I.cos (I.fn .arccos y * 2⁻¹) ∧
      I.root r₃ 2 = 2 * (I.sin (I.fn .arccos y * 2⁻¹) * I.cos (I.fn .arccos y * 2⁻¹)) := by
  subst h1 h2 h3
  obtain ⟨h1, h2, h3, h4⟩ := C.arccos_half _ h
  exact ⟨⟨h1, h2, C.inv.arcsin_root _ ((C.inv.arccos_iff _).1 h)⟩, h3, h4,
    by rw [← C.val.sin_arccos _ h, (C.cosh_sinh_cos_sin_eq_half_angle _).2.2]⟩

theorem HalfPowerDerivativeLaws.root_eq_half_arcsin (C : HalfPowerDerivativeLaws I P) {c y r : 𝕜} (hc : c ^ 2 = 1)
    (h : I.fnDefined .arcsin y) (h1 : r = 1 - y ^ 2) : I.rootDefined r 2 ∧
      I.root r 2 = (I.cos (I.fn .arcsin y * 2⁻¹) + -(c * I.sin (I.fn .arcsin y * 2⁻¹))) *
        (I.cos (I.fn .arcsin y * 2⁻¹) + c * I.sin (I.fn .arcsin y * 2⁻¹)) := by
  subst h1
  refine ⟨C.inv.arcsin_root _ h, ?_⟩
  rw [← C.val.cos_arcsin _ h]
  linear_combination (C.cosh_sinh_cos_sin_eq_half_angle (I.fn .arcsin y)).2.1 - C.fn.sq (I.fn .arcsin y * 2⁻¹) +
    I.sin (I.fn .arcsin y * 2⁻¹) ^ 2 * hc

end OSR.Toolkit
