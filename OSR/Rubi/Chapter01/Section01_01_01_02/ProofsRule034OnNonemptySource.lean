module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRule034OneOverTwoSqrtsOfLinearSubstitution
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004

@[expose] public section

/-!
# Proportional real radicands with opposite signs

When the slopes have opposite signs and the determinant is zero, there is no
regular real source point. The extra determinant test is required only on the
remaining branch of the real parameter range.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample Filter Topology

/-- Preserve the substitution and residual integrand. Opposite slopes cannot have
both radicands strictly positive when their determinant is zero. -/
def rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitutionOnNonemptySource : CalculusRule :=
  { rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution with
    id := rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution.id ++ "OnNonemptySource"
    legacyId := rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution.legacyId
    conditions := [.or
      (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0))
      (.gt (.int 0) (.app2 .mul (.var "b") (.var "d")))] }

private theorem real_radicands_pos {u v : ℝ}
    (hu : FieldInterpretation.real.rootDefined u 2)
    (hv : FieldInterpretation.real.rootDefined v 2)
    (h : (FieldInterpretation.real.root u 2 ≠ 0 ∧ FieldInterpretation.real.root v 2 ≠ 0) ∨
      PowerExtension.real.powDefined (FieldInterpretation.real.root u 2 * FieldInterpretation.real.root v 2) (-1)) :
    0 < u ∧ 0 < v := by
  have ⟨hu0, hv0⟩ := h.elim id fun hp =>
    mul_ne_zero_iff.1 ((real_powDefined_iff _ _).1 hp |>.elim ne_of_gt And.left)
  have ⟨hu2, _⟩ := Section01_01_01_02.real_root_sq_and_hasDerivAt u hu hu0
  have ⟨hv2, _⟩ := Section01_01_01_02.real_root_sq_and_hasDerivAt v hv hv0
  constructor
  · rw [← hu2]; exact sq_pos_of_ne_zero hu0
  · rw [← hv2]; exact sq_pos_of_ne_zero hv0

/-- At any regular source point the opposite-slopes alternative forces the
nonzero determinant already used by the nondegenerate proof. -/
theorem rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitutionOnNonemptySource_holds_real :
    rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitutionOnNonemptySource.HoldsForAllExponents .real := by
  intro env hc t hF
  apply rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitutionNondegenerate_holds_real env ?_ t hF
  intro c hmem
  simp only [rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitutionNondegenerate, List.mem_singleton] at hmem
  subst c
  have h := hc _ (List.mem_cons_self)
  rcases h with h | h
  · exact h
  have hs : env "b" * env "d" < 0 := by
    simpa [evalWithPowers, FieldInterpretation.real] using h.2.2
  have hSource := hF.self_of_nhds
  simp [rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitutionOnNonemptySource,
    rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution, DefinedWithPowers, evalWithPowers,
    Function.update] at hSource
  have ⟨hu, hv⟩ := real_radicands_pos hSource.1.1 hSource.1.2 hSource.2
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  intro hZero
  have he : env "d" * (env "a" + env "b" * t) = env "b" * (env "c" + env "d" * t) := by
    linear_combination -hZero
  rcases mul_neg_iff.1 hs with ⟨hb, hd⟩ | ⟨hb, hd⟩
  · linarith [mul_neg_of_neg_of_pos hd hu, mul_pos hb hv]
  · linarith [mul_pos hd hu, mul_neg_of_neg_of_pos hb hv]

/-- Under the source's nonzero slopes, the printed substitution is singular
at a regular source point exactly when the determinant vanishes and the slopes
have the same sign. The denominator here is the literal `b - d y²`. -/
theorem Section01_01_01_02.real_sqrt_ratio_residual_nonzero_iff
    (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (∀ t : ℝ, 0 < a + b * t → 0 < c + d * t →
      b - d * (Real.sqrt (a + b * t) / Real.sqrt (c + d * t)) ^ 2 ≠ 0) ↔
    b * c ≠ a * d ∨ b * d < 0 := by
  have numerator (t : ℝ) (hu : 0 < a + b * t) (hv : 0 < c + d * t) :
      b - d * (Real.sqrt (a + b * t) / Real.sqrt (c + d * t)) ^ 2 =
        (b * c - a * d) / (c + d * t) := by
    rw [div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
    field_simp [hv.ne']
    ring
  constructor
  · intro h
    by_contra! hn
    have hprod : 0 < b * d := lt_of_le_of_ne hn.2 (Ne.symm (mul_ne_zero hb hd))
    let t := (1 - c) / d
    have hv : c + d * t = 1 := by dsimp [t]; field_simp [hd]; ring
    have he : d * (a + b * t) = b := by
      calc
        d * (a + b * t) = b * (c + d * t) := by linear_combination -hn.1
        _ = b := by rw [hv, mul_one]
    have hu : 0 < a + b * t := by
      have he' : a + b * t = b / d := (eq_div_iff hd).2 (by simpa [mul_comm] using he)
      rw [he']
      exact div_pos_iff.2 (mul_pos_iff.1 hprod)
    exact h t hu (by rw [hv]; exact one_pos) (by rw [numerator t hu (by rw [hv]; exact one_pos), hn.1, sub_self, zero_div])
  · intro h t hu hv
    rw [numerator t hu hv]
    apply div_ne_zero _ hv.ne'
    apply sub_ne_zero.mpr
    rcases h with h | h
    · exact h
    intro hZero
    have he : d * (a + b * t) = b * (c + d * t) := by linear_combination -hZero
    rcases mul_neg_iff.1 h with ⟨hb', hd'⟩ | ⟨hb', hd'⟩
    · linarith [mul_neg_of_neg_of_pos hd' hu, mul_pos hb' hv]
    · linarith [mul_pos hd' hu, mul_neg_of_neg_of_pos hb' hv]

private theorem exists_complex_regular_radicals_of_proportional {a b c d : ℂ}
    (hb : b ≠ 0) (hd : d ≠ 0) (hdet : b * c = a * d) :
    ∃ t : ℂ, a + b * t ∈ Complex.slitPlane ∧ c + d * t ∈ Complex.slitPlane := by
  have hformula (u : ℂ) : a + b * ((u - c) / d) = (b / d) * u := by
    field_simp [hd]
    linear_combination -hdet
  have hsource (u : ℂ) : c + d * ((u - c) / d) = u := by field_simp [hd]; ring
  have hpair (u : ℂ) (hu : u ∈ Complex.slitPlane) (hbu : (b / d) * u ∈ Complex.slitPlane) :
      ∃ t : ℂ, a + b * t ∈ Complex.slitPlane ∧ c + d * t ∈ Complex.slitPlane :=
    ⟨(u - c) / d, by rwa [hformula], by rwa [hsource]⟩
  let w := (b / d) * Complex.I
  have hI : Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hnI : -Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  by_cases hw : w ∈ Complex.slitPlane
  · exact hpair Complex.I hI hw
  · apply hpair (-Complex.I) hnI
    rw [mul_neg]
    change -w ∈ Complex.slitPlane
    have hne : w ≠ 0 := mul_ne_zero (div_ne_zero hb hd) Complex.I_ne_zero
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hw
    have hRe : w.re ≠ 0 := by
      intro hz
      apply hne
      apply Complex.ext <;> simp [hz, hw.2]
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using lt_of_le_of_ne hw.1 hRe))

/-- The complex source has regular points even at determinant zero: one may
choose the second radicand to be either i or −i. Hence the single determinant
condition is exact on the written source's nonzero slopes. -/
theorem Section01_01_01_02.complex_sqrt_ratio_residual_nonzero_iff
    (a b c d : ℂ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (∀ t : ℂ, a + b * t ∈ Complex.slitPlane → c + d * t ∈ Complex.slitPlane →
      b - d * (ComplexFunctions.sqrt (a + b * t) / ComplexFunctions.sqrt (c + d * t)) ^ 2 ≠ 0) ↔
    b * c ≠ a * d := by
  have hs (z : ℂ) : ComplexFunctions.sqrt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
  have numerator (t : ℂ) (hv : c + d * t ∈ Complex.slitPlane) :
      b - d * (ComplexFunctions.sqrt (a + b * t) / ComplexFunctions.sqrt (c + d * t)) ^ 2 =
        (b * c - a * d) / (c + d * t) := by
    rw [div_pow, hs, hs]
    field_simp [Complex.slitPlane_ne_zero hv]
    ring
  constructor
  · intro h hdet
    obtain ⟨t, hu, hv⟩ := exists_complex_regular_radicals_of_proportional hb hd hdet
    apply h t hu hv
    rw [numerator t hv, hdet, sub_self, zero_div]
  · intro h t _ hv
    rw [numerator t hv]
    exact div_ne_zero (sub_ne_zero.mpr h) (Complex.slitPlane_ne_zero hv)

end OSR.Rubi
