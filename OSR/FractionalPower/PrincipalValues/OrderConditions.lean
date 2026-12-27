module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Order conditions over ℂ

Over ℂ, `0 < z` in a condition says that `z` is real and positive.  So the number is off the cut `(-∞, 0]`.
-/

namespace OSR.FractionalPower

open OSR

variable {E : HeadInterpretation ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E

theorem complexWithHeads_pow_eq_cpow (E : HeadInterpretation ℂ) (u v : ℂ) : (PowerExtension.complexWithHeads E).pow u v = u ^ v := rfl

theorem off_cut_of_lt {z w u : ℂ} (h : (J).lt z w) (hu : u = w - z) : u ∈ Complex.slitPlane ∨ u = 0 := by
  subst hu
  obtain ⟨-, -, h⟩ := h
  exact .inl (.inl (by simpa using h))

theorem off_cut_of_le {z w u : ℂ} (h : (J).lt z w ∨ w = z) (hu : u = w - z) : u ∈ Complex.slitPlane ∨ u = 0 :=
  h.elim (off_cut_of_lt · hu) fun h => .inr (hu.trans (sub_eq_zero.2 h))

theorem neg_mul_mem_slitPlane {a c : ℂ} (ha : (J).lt a 0) (hc : (J).lt 0 c) : -(a * c) ∈ Complex.slitPlane := by
  obtain ⟨h1, -, h2⟩ := ha
  obtain ⟨-, h3, h4⟩ := hc
  simp only [Complex.zero_re] at h2 h4
  exact .inl (by simp [h1, h3]; nlinarith)

/-- If `b` and `b * log F` are negative, `F` is a real number above 1. -/
theorem mem_slitPlane_of_mul_log_neg {b F : ℂ} (hb : (J).lt b 0) (h : (J).lt (b * (J).ln F) 0) : F ∈ Complex.slitPlane := by
  obtain ⟨h1, -, h2⟩ := hb
  change (J).lt (b * Complex.log F) 0 at h
  obtain ⟨h3, -, h4⟩ := h
  simp only [Complex.zero_re] at h2 h4
  have h5 : F.arg = 0 := by simpa [h1, h2.ne, Complex.log_im] using h3
  refine Complex.mem_slitPlane_iff_arg.2 ⟨h5 ▸ Real.pi_pos.ne, fun h0 => ?_⟩
  simp [h0] at h4

end OSR.FractionalPower
