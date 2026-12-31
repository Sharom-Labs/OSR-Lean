module

public import OSR.RubiExtension.Chapter03.Section03_06.MobiusLogQuotient
import OSR.RubiExtension.Chapter03.Section03_06.MobiusStationary

@[expose] public noncomputable section

/-! # Dispatch for the two logarithmic quotient patterns

The numerator shape is fixed by the written integrand. Dispatch uses the
determinant first, and only a stationary ratio allows a constant complex
logarithm on its cut. -/

namespace OSR.RubiExtension.Logarithms

variable {F : Type} [RCLike F]

def mobiusNumeratorArg (reciprocal : Bool) (A B : F) : F :=
  if reciprocal then 1-B/A else 1-A/B

def mobiusLogWeight (reciprocal : Bool) (ℓ : F → F) (k A B : F) : F :=
  let L := ℓ (A/B)
  let N := ℓ (mobiusNumeratorArg reciprocal A B)
  (if reciprocal then -k/(A*(A-B)*L) else k/(B*(B-A)*L))+k*N/(A*B*L^2)

private theorem stationary_mobius_cover (reciprocal : Bool) (ℓ : F → F) (a b c d k x : F)
    (hδ : mobiusDeterminant a b c d = 0)
    (hu : mobiusLinear a b x/mobiusLinear c d x ≠ 0)
    (hv : mobiusNumeratorArg reciprocal (mobiusLinear a b x) (mobiusLinear c d x) ≠ 0)
    (hlog : let u := mobiusLinear a b x/mobiusLinear c d x; u ≠ 0 → u ≠ 1 → ℓ u ≠ 0) :
    ∃ G : F → F, HasDerivAt G
      (mobiusLogWeight reciprocal ℓ k (mobiusLinear a b x) (mobiusLinear c d x)) x := by
  have hB := (div_ne_zero_iff.mp hu).2
  have hu₁ : mobiusLinear a b x/mobiusLinear c d x ≠ 1 := by
    intro h
    have eqAB : mobiusLinear a b x = mobiusLinear c d x := by
      simpa only [one_mul] using (div_eq_iff hB).mp h
    apply hv
    simp [mobiusNumeratorArg, eqAB, hB]
  by_cases hd : d = 0
  · subst d
    have hc : c ≠ 0 := by simpa [mobiusLinear] using hB
    have hb : b = 0 := by
      have e : b*c = 0 := by simpa [mobiusDeterminant] using hδ
      exact (mul_eq_zero.mp e).resolve_right hc
    subst b
    exact ⟨_, by simpa only [mobiusLinear, zero_mul, add_zero, mul_one]
      using (hasDerivAt_id' x).const_mul (mobiusLogWeight reciprocal ℓ k a c)⟩
  have ratio : mobiusLinear a b x/mobiusLinear c d x = b/d := by
    apply (div_eq_iff hB).mpr
    unfold mobiusLinear
    unfold mobiusDeterminant at hδ
    field_simp
    linear_combination -hδ
  have hL := hlog hu hu₁
  rw [ratio] at hu hu₁ hL
  cases reciprocal
  · exact ⟨_, mobius_stationary_direct ℓ a b c d k x hd hδ hB hu hu₁ hL⟩
  · exact ⟨_, mobius_stationary_reciprocal ℓ a b c d k x hd hδ hB hu hu₁ hL⟩

/-- Both real shapes include their constant-ratio and fully constant cases. -/
theorem mobius_log_quotient_cover_real (reciprocal : Bool) (a b c d k x : ℝ)
    (hu : 0 < mobiusLinear a b x/mobiusLinear c d x)
    (hv : 0 < mobiusNumeratorArg reciprocal (mobiusLinear a b x) (mobiusLinear c d x)) :
    ∃ G : ℝ → ℝ, HasDerivAt G
      (mobiusLogWeight reciprocal Real.log k (mobiusLinear a b x) (mobiusLinear c d x)) x := by
  by_cases hd : mobiusDeterminant a b c d = 0
  · exact stationary_mobius_cover reciprocal Real.log a b c d k x hd hu.ne' hv.ne'
      (fun _ hu₁ => real_log_nonzero_of_pos hu hu₁)
  · cases reciprocal
    · exact ⟨_, rubiExtension03_06MobiusLogQuotient_holds_real a b c d k x hd hu hv⟩
    · exact ⟨_, rubiExtension03_06MobiusLogQuotientReciprocal_holds_real a b c d k x hd hu hv⟩

/-- The complex stationary branches use the values of the written logs.
The varying branches require differentiability of both written logs. -/
theorem mobius_log_quotient_cover_complex (reciprocal : Bool) (a b c d k x : ℂ)
    (hu : mobiusLinear a b x/mobiusLinear c d x ≠ 0)
    (hv : mobiusNumeratorArg reciprocal (mobiusLinear a b x) (mobiusLinear c d x) ≠ 0)
    (hcut : mobiusDeterminant a b c d ≠ 0 →
      mobiusLinear a b x/mobiusLinear c d x ∈ Complex.slitPlane ∧
      mobiusNumeratorArg reciprocal (mobiusLinear a b x) (mobiusLinear c d x) ∈ Complex.slitPlane) :
    ∃ G : ℂ → ℂ, HasDerivAt G
      (mobiusLogWeight reciprocal Complex.log k (mobiusLinear a b x) (mobiusLinear c d x)) x := by
  by_cases hd : mobiusDeterminant a b c d = 0
  · exact stationary_mobius_cover reciprocal Complex.log a b c d k x hd hu hv
      complex_log_nonzero_of_ne
  · obtain ⟨hu', hv'⟩ := hcut hd
    cases reciprocal
    · exact ⟨_, rubiExtension03_06MobiusLogQuotient_holds_complex a b c d k x hd hu' hv'⟩
    · exact ⟨_, rubiExtension03_06MobiusLogQuotientReciprocal_holds_complex a b c d k x hd hu' hv'⟩

end OSR.RubiExtension.Logarithms
