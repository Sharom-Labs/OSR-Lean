module

public import OSR.HeadSemantics

@[expose] public section

/-! # The domain of a flattened nested affine power on the complex cut -/

namespace OSR.Toolkit
open OSR OSR.FractionalPower

/-- A defined nested power can fail to flatten only at a negative real base,
    with an even inner order and a nonintegral product of orders. -/
theorem pow_defined_flattened_affine_complex {E : HeadInterpretation ℂ} {u k m : ℂ}
    (h₁ : (PowerExtension.complexWithHeads E).powDefined u k)
    (h₂ : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow u k) m)
    (h₃ : (∀ j : ℤ, ¬(FieldInterpretation.complex.withHeadInterpretation E).toInt? (k * 2⁻¹) = some j) ∨
      ∃ j : ℤ, (FieldInterpretation.complex.withHeadInterpretation E).toInt? (k * m) = some j) :
    (PowerExtension.complexWithHeads E).powDefined u (k*m) := by
  by_cases hs : u ∈ Complex.slitPlane
  · exact .inl hs
  obtain ⟨hu, j, rfl⟩ := h₁.resolve_left hs
  let I := FieldInterpretation.complex.withHeadInterpretation E
  rcases h₃ with hn | ⟨l, hl⟩
  · have hj : Odd j := by
      rcases Int.even_or_odd j with ⟨v, rfl⟩ | h
      · exact False.elim (hn v ((I.toInt?_eq _ _).2 (by push_cast; ring)))
      · exact h
    have him : u.im = 0 := by simpa [Complex.mem_slitPlane_iff] using (not_or.mp (mt Complex.mem_slitPlane_iff.mpr hs)).2
    have hle : u.re ≤ 0 := le_of_not_gt (not_or.mp (mt Complex.mem_slitPlane_iff.mpr hs)).1
    have hcast : (u.re : ℂ) = u := Complex.ext rfl (by simp [him])
    have hneg : u.re < 0 := lt_of_le_of_ne hle (fun h => hu (by rw [← hcast, h]; simp))
    have hout : (PowerExtension.complexWithHeads E).pow u (j : ℂ) ∉ Complex.slitPlane := by
      change u ^ (j : ℂ) ∉ Complex.slitPlane
      rw [Complex.cpow_intCast, ← hcast, ← Complex.ofReal_zpow]
      exact fun h => (hj.zpow_neg hneg).not_gt (Complex.ofReal_mem_slitPlane.mp h)
    obtain ⟨-, l, rfl⟩ := h₂.resolve_left hout
    exact .inr ⟨hu, j * l, by push_cast; ring⟩
  · exact .inr ⟨hu, l, (I.toInt?_eq _ _).1 hl⟩

end OSR.Toolkit
