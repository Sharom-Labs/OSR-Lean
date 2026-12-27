module

public import OSR.Heads.OffCutComplex
public import OSR.MappingEvidence.Heads

@[expose] public section

/-!
# What `osr1#off_cut_complex` says about a constant

Obligations of the settled head `osr1#off_cut_complex` (`OSRExport/SettledHeads.lean`).
-/

namespace OSR.MappingEvidence

open OSR.Heads

/-- Over ℂ, for a constant function: the constant is neither 0 nor a negative real number. -/
theorem offCutComplex_const_iff (c : ℂ) :
    HeadPredicateHolds offCutComplexMeaning [⟨fun _ => c, fun _ => True⟩] ↔ c ≠ 0 ∧ ¬∃ r : ℝ, r < 0 ∧ c = r := by
  simp only [HeadPredicateHolds, offCutComplexMeaning, true_and, forall_const, Complex.mem_slitPlane_iff]
  constructor
  · rintro h
    refine ⟨fun h0 => by simp [h0] at h, fun ⟨r, hr, hc⟩ => ?_⟩
    simp only [hc, Complex.ofReal_re, Complex.ofReal_im, ne_eq, not_true_eq_false, or_false] at h
    exact h.not_gt hr
  · rintro ⟨h0, h1⟩
    by_contra! h
    exact h1 ⟨c.re, lt_of_le_of_ne h.1 fun h2 => h0 (Complex.ext h2 h.2), Complex.ext rfl h.2⟩

/-- Over ℝ the condition always holds. -/
theorem offCutComplex_real (fs : List (PartialFunction ℝ)) : HeadPredicateHolds offCutComplexMeaningReal fs := trivial

end OSR.MappingEvidence
