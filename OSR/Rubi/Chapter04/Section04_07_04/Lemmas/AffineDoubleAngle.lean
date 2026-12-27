module

public import OSR.FractionalPower.Functions

@[expose] public section
noncomputable section

namespace OSR.Rubi.AffineDoubleAngle
open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- An aligned second angle may run in either direction. The phase is measured from
    the doubled first angle in that same direction. -/
theorem values {I : FieldInterpretation 𝕜} (T : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u)
    {a b c d : 𝕜} (t : 𝕜) (hb : b ≠ 0) (hd : d = 2 * b ∨ d = -(2 * b))
    (hp : I.sin (c - d * a / b) = 0) :
    let k := I.cos (c - d * a / b)
    let S := 2 * I.sin (a + b * t) * I.cos (a + b * t)
    let C := 1 - 2 * I.sin (a + b * t) ^ 2
    (d = 2 * b ∧ I.sin (c + d * t) = S * k ∧ I.cos (c + d * t) = C * k) ∨
    (d = -(2 * b) ∧ I.sin (c + d * t) = -(S * k) ∧ I.cos (c + d * t) = C * k) := by
  dsimp only
  rcases hd with hd | hd
  · have h : c + d * t = 2 * (a + b * t) + (c - d * a / b) := by
      rw [hd]
      field_simp
      ring
    exact Or.inl ⟨hd, by rw [h, T.sin_add, T.sin_two, hp, mul_zero, add_zero],
      by rw [h, T.cos_add, T.cos_two, hp, mul_zero, sub_zero]⟩
  · have h : c + d * t = -(2 * (a + b * t)) + (c - d * a / b) := by
      rw [hd]
      field_simp
      ring
    exact Or.inr ⟨hd, by rw [h, T.sin_add, sn, T.sin_two, hp, mul_zero, add_zero, neg_mul],
      by rw [h, T.cos_add, cs, T.cos_two, hp, mul_zero, sub_zero]⟩

/-- If the recurrence shifts the doubled sine by an odd power, its sign must agree
    with the forward double-angle sine even when the angle runs backward. -/
theorem signed_values [CharZero 𝕜] {I : FieldInterpretation 𝕜} (T : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u)
    {a b c d : 𝕜} (t : 𝕜) (hb : b ≠ 0) (hd : d = 2 * b ∨ d = -(2 * b))
    (hp : d * I.cos (c - d * a / b) = 2 * b) :
    let S := 2 * I.sin (a + b * t) * I.cos (a + b * t)
    let C := 1 - 2 * I.sin (a + b * t) ^ 2
    I.sin (c + d * t) = S ∧
    ((d = 2 * b ∧ I.cos (c + d * t) = C) ∨ (d = -(2 * b) ∧ I.cos (c + d * t) = -C)) := by
  dsimp only
  have hsq := T.sq (c - d * a / b)
  have hsign : (d = 2 * b ∧ I.cos (c - d * a / b) = 1) ∨
      (d = -(2 * b) ∧ I.cos (c - d * a / b) = -1) := by
    have h2b : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
    rcases hd with hd | hd
    · exact Or.inl ⟨hd, mul_left_cancel₀ h2b (by simpa [hd] using hp)⟩
    · refine Or.inr ⟨hd, mul_left_cancel₀ (neg_ne_zero.mpr h2b) ?_⟩
      simpa [hd] using hp
  have hs : I.sin (c - d * a / b) = 0 := by
    rcases hsign with ⟨_, h⟩ | ⟨_, h⟩ <;> simpa [h, pow_eq_zero_iff] using hsq
  have H := values T sn cs t hb hd hs
  rcases hsign with ⟨h, hk⟩ | ⟨h, hk⟩
  · rcases H with ⟨_, hS, hC⟩ | ⟨h', _, _⟩
    · exact ⟨by simpa [hk] using hS, Or.inl ⟨h, by simpa [hk] using hC⟩⟩
    · have he : (4 : 𝕜) * b = 0 := by linear_combination h' - h
      exact False.elim (hb ((mul_eq_zero.mp he).resolve_left (by norm_num)))
  · rcases H with ⟨h', _, _⟩ | ⟨_, hS, hC⟩
    · have he : (4 : 𝕜) * b = 0 := by linear_combination h - h'
      exact False.elim (hb ((mul_eq_zero.mp he).resolve_left (by norm_num)))
    · exact ⟨by simpa [hk] using hS, Or.inr ⟨h, by simpa [hk] using hC⟩⟩

end OSR.Rubi.AffineDoubleAngle
