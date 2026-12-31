module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.Hypergeometric2F1
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section

/-! The two fixed Gauss letters for a nonzero pole in an affine power coordinate. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K} {Off : K → Prop}

private theorem gauss_letter (D : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off)
    {v a z : K} (l : ℕ) (ha : ¬ IsNonpositiveInteger a)
    (hd : P.powDefined v a) (ho : Off (z * v)) :
    HasDerivAt (fun x => P.pow x a / a * F (l : K) a (a + 1) (z * x))
      (P.pow v a / v * (1 - z * v) ^ (-(l : ℤ))) v := by
  have hv := D.ne_zero _ _ hd
  have ha0 : a ≠ 0 := fun he => ha ⟨0, by simpa using he⟩
  have h₁ : HasDerivAt (fun x => P.pow x a) (a * v⁻¹ * P.pow v a) v :=
    (D.hasDerivAt_pow_div hd).congr_deriv (by ring)
  have h₂ : HasDerivAt (fun x => z * x) (v⁻¹ * (z * v)) v :=
    ((hasDerivAt_id' v).const_mul z).congr_deriv (by field_simp)
  have h := H.hasDerivAt_factor_mul ha rfl (p := -(l : K)) rfl ho h₁ h₂
  have he : P.pow (1 - z * v) (-(l : K)) = (1 - z * v) ^ (-(l : ℤ)) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, D.pow_int]
  rw [he] at h
  refine (h.div_const a |>.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => by ring)
  field_simp

private theorem pole_direct (D : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off)
    {t h p : K} (l : ℕ) (hh : h ≠ 0) (ht : t ≠ h)
    (hp : P.powDefined t p) (ha : ¬ IsNonpositiveInteger (p + 1)) (ho : Off (t / h)) :
    HasDerivAt (fun x => ((-h) ^ (-(l : ℤ))) * (P.pow x (p + 1) / (p + 1) *
      F (l : K) (p + 1) (p + 1 + 1) (x / h))) (P.pow t p / (t - h)^l) t := by
  have ht0 := D.ne_zero _ _ hp
  have hd := D.defined_of_eq_add_int 1 hp (by simp : p + 1 = p + (1 : ℤ))
  have hd' := gauss_letter D H l ha hd (z := h⁻¹) (by simpa [div_eq_mul_inv, mul_comm] using ho)
  have hd'' := hd'.const_mul ((-h) ^ (-(l : ℤ)))
  simp only [← div_eq_inv_mul] at hd''
  refine hd''.congr_deriv ?_
  have he : 1 - t / h = (t - h) / (-h) := by field_simp; ring
  rw [D.pow_add_one p ht0, he, div_zpow, mul_div_cancel_right₀ _ ht0]
  calc
    _ = P.pow t p * (t - h) ^ (-(l : ℤ)) := by
      rw [mul_left_comm, mul_comm ((-h) ^ (-(l : ℤ))), div_mul_cancel₀ _ (zpow_ne_zero _ (neg_ne_zero.2 hh))]
    _ = _ := by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]


private theorem pole_reciprocal (D : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (R : PowersOfReciprocalsLaw P)
    {t h p : K} (l : ℕ) (ht : t ≠ h) (hp : P.powDefined t p)
    (ha : ¬ IsNonpositiveInteger ((l : K) - p - 1)) (ho : Off (h / t)) :
    HasDerivAt (fun x => -(P.pow x⁻¹ ((l : K) - p - 1) / ((l : K) - p - 1) *
      F (l : K) ((l : K) - p - 1) ((l : K) - p - 1 + 1) (h / x))) (P.pow t p / (t - h)^l) t := by
  have ht0 := D.ne_zero _ _ hp
  obtain ⟨hs, he⟩ := R _ _ hp
  have e : (l : K) - p - 1 = -p + ((l : ℤ) - 1 : ℤ) := by push_cast; ring
  have hh := gauss_letter D H l ha (D.defined_of_eq_add_int ((l : ℤ) - 1) hs e)
    (z := h) (by simpa [div_eq_mul_inv] using ho)
  have hh' := (hh.comp t (hasDerivAt_inv ht0)).neg
  refine (hh'.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  swap
  · simp [Function.comp_def, div_eq_mul_inv]
  change -(P.pow t⁻¹ _ / t⁻¹ * (1 - h * t⁻¹) ^ (-(l : ℤ)) * (-(t ^ 2)⁻¹)) = _
  rw [← div_eq_mul_inv]
  have hsub : 1 - h / t = (t - h) / t := by field_simp
  rw [D.pow_eq_pow_mul_zpow ((l : ℤ) - 1) (inv_ne_zero ht0) e, he, hsub, div_zpow]
  rw [inv_zpow, zpow_sub₀ ht0, zpow_one, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp [sub_ne_zero.mpr ht]
  <;> simp [zpow_neg, ht0]

def DirectPoleStatement (P : PowerExtension I) (F : K → K → K → K → K) (Off : K → Prop) : Prop :=
  ∀ (h p t : K) (l : ℕ), 0 < l → h ≠ 0 → (∀ k : ℤ, p ≠ k) →
    P.powDefined t p → t ≠ h → Off (t / h) →
    HasDerivAt (fun x => (-h) ^ (-(l : ℤ)) * (P.pow x (p + 1) / (p + 1) *
      F (l : K) (p + 1) (p + 1 + 1) (x / h))) (P.pow t p / (t - h)^l) t

def ReciprocalPoleStatement (P : PowerExtension I) (F : K → K → K → K → K) (Off : K → Prop) : Prop :=
  ∀ (h p t : K) (l : ℕ), 0 < l → h ≠ 0 → (∀ k : ℤ, p ≠ k) →
    P.powDefined t p → t ≠ h → Off (h / t) →
    HasDerivAt (fun x => -(P.pow x⁻¹ ((l : K) - p - 1) / ((l : K) - p - 1) *
      F (l : K) ((l : K) - p - 1) ((l : K) - p - 1 + 1) (h / x))) (P.pow t p / (t - h)^l) t

private theorem direct_pole_statement (D : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) : DirectPoleStatement P F Off := by
  intro h p t l _ hh hp hd ht ho
  apply pole_direct D H l hh ht hd _ ho
  apply Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast
  intro k hk
  exact hp (k - 1) (by push_cast; linear_combination hk)

private theorem reciprocal_pole_statement (D : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (R : PowersOfReciprocalsLaw P) :
    ReciprocalPoleStatement P F Off := by
  intro h p t l _ _ hp hd ht ho
  apply pole_reciprocal D H R l ht hd _ ho
  apply Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast
  intro k hk
  exact hp ((l : ℤ) - 1 - k) (by push_cast; linear_combination -hk)

theorem direct_pole_holds_real :
    DirectPoleStatement PowerExtension.real realHypergeometric2F1 (· < 1) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hypergeometric2F1_allHeadsHaveMeaning_real
  exact direct_pole_statement (P := PowerExtension.realWithHeads E) (.realWithHeads E) (.real (by simp) hE)

theorem reciprocal_pole_holds_real :
    ReciprocalPoleStatement PowerExtension.real realHypergeometric2F1 (· < 1) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hypergeometric2F1_allHeadsHaveMeaning_real
  exact reciprocal_pole_statement (P := PowerExtension.realWithHeads E) (.realWithHeads E) (.real (by simp) hE) (.realWithHeads E)

theorem direct_pole_holds_complex :
    DirectPoleStatement PowerExtension.complex hypergeometric2F1 (fun z => 1 - z ∈ Complex.slitPlane) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hypergeometric2F1_allHeadsHaveMeaning_complex
  exact direct_pole_statement (P := PowerExtension.complexWithHeads E) (.complexWithHeads E) (.complex (by simp) hE)

theorem reciprocal_pole_holds_complex :
    ReciprocalPoleStatement PowerExtension.complex hypergeometric2F1 (fun z => 1 - z ∈ Complex.slitPlane) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hypergeometric2F1_allHeadsHaveMeaning_complex
  exact reciprocal_pole_statement (P := PowerExtension.complexWithHeads E) (.complexWithHeads E) (.complex (by simp) hE) (.complexWithHeads E)

theorem real_pole_letters_cover {z : ℝ} (hz : z ≠ 1) : z < 1 ∨ z⁻¹ < 1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · exact Or.inl h
  · exact Or.inr (inv_lt_one_of_one_lt₀ h)

theorem complex_pole_letters_cover {z : ℂ} (hz : z ≠ 1) :
    1 - z ∈ Complex.slitPlane ∨ 1 - z⁻¹ ∈ Complex.slitPlane := by
  by_cases h : 1 - z ∈ Complex.slitPlane
  · exact Or.inl h
  right
  have hn : 0 ≤ z.re - 1 ∧ z.im = 0 := by
    simpa [Complex.mem_slitPlane_iff, sub_nonpos, sub_nonneg] using h
  have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hn.2)
  have hr : z.re ≠ 1 := fun hr => hz (by rw [he, hr, Complex.ofReal_one])
  have hh := (real_pole_letters_cover hr).resolve_left (not_lt.mpr (sub_nonneg.mp hn.1))
  rw [he, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_mem_slitPlane.2 (sub_pos.mpr hh)

/-- On every regular source point, one of the two written argument guards holds. -/
theorem pole_chart_coverage_real {h t : ℝ} (hh : h ≠ 0) (ht : t ≠ h) :
    t / h < 1 ∨ h / t < 1 := by
  simpa only [inv_div] using real_pole_letters_cover
    (show t / h ≠ 1 from fun h1 => ht ((div_eq_iff hh).mp h1 |>.trans (one_mul h)))

theorem pole_chart_coverage_complex {h t : ℂ} (hh : h ≠ 0) (ht : t ≠ h) :
    1 - t / h ∈ Complex.slitPlane ∨ 1 - h / t ∈ Complex.slitPlane := by
  simpa only [inv_div] using complex_pole_letters_cover
    (show t / h ≠ 1 from fun h1 => ht ((div_eq_iff hh).mp h1 |>.trans (one_mul h)))

end OSR.RubiExtension.ComposedPowers
