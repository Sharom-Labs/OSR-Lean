module

public import OSR.RubiExtension.Chapter03.Section03_06.MobiusLogQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-! # Stationary ratios with a varying denominator -/

namespace OSR.RubiExtension.Logarithms

section

variable {F : Type} [Field F]

private theorem proportional (a b c d x : F) (hd : d ≠ 0)
    (hδ : mobiusDeterminant a b c d = 0) :
    mobiusLinear a b x = (b/d)*mobiusLinear c d x := by
  unfold mobiusDeterminant at hδ
  unfold mobiusLinear
  field_simp
  linear_combination -hδ

private theorem direct_weight (k A B r L N : F) (h : A = r*B)
    (hB : B ≠ 0) (hr : r ≠ 0) (h₁ : 1-r ≠ 0) (hL : L ≠ 0) :
    (k/((1-r)*L)+k*N/(r*L^2))/B^2 = k/(B*(B-A)*L)+k*N/(A*B*L^2) := by
  rw [h, show B-r*B = (1-r)*B by ring]
  field_simp [hB, hr, h₁, hL]

private theorem reciprocal_weight (k A B r L N : F) (h : A = r*B)
    (hB : B ≠ 0) (hr : r ≠ 0) (h₁ : r-1 ≠ 0) (hL : L ≠ 0) :
    (-k/(r*(r-1)*L)+k*N/(r*L^2))/B^2 = -k/(A*(A-B)*L)+k*N/(A*B*L^2) := by
  rw [h, show r*B-B = (r-1)*B by ring]
  field_simp [hB, hr, h₁, hL]

end

section

variable {F : Type} [RCLike F]

private theorem stationary_primitive (c d v x : F) (hd : d ≠ 0) (hB : mobiusLinear c d x ≠ 0) :
    HasDerivAt (fun t => -v/(d*mobiusLinear c d t)) (v/(mobiusLinear c d x)^2) x := by
  have H : HasDerivAt (mobiusLinear c d) d x := by
    change HasDerivAt (fun t : F => c + d*t) d x
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul d).const_add c
  simp only [div_eq_mul_inv]
  apply (((H.const_mul d).inv (mul_ne_zero hd hB)).const_mul (-v)).congr_deriv
  field_simp

private theorem ratio_at {A B r : F} (h : A = r*B) (hB : B ≠ 0) : A/B = r := by
  rw [h, mul_div_cancel_right₀ _ hB]

private theorem inverse_ratio_at {A B r : F} (h : A = r*B) (hB : B ≠ 0) : B/A = r⁻¹ := by
  rw [h, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]

/-- If the ratio is constant, the direct two-term weight is a constant times `1/B²`. -/
theorem mobius_stationary_direct (ℓ : F → F) (a b c d k x : F)
    (hd : d ≠ 0) (hδ : mobiusDeterminant a b c d = 0) (hB : mobiusLinear c d x ≠ 0)
    (hr : b/d ≠ 0) (h₁ : b/d ≠ 1) (hL : ℓ (b/d) ≠ 0) :
    let r := b/d
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let v := k/((1-r)*ℓ r)+k*ℓ (1-r)/(r*(ℓ r)^2)
    let L := ℓ (A x/B x)
    HasDerivAt (fun t => -v/(d*B t))
      (k/(B x*(B x-A x)*L)+k*ℓ (1-A x/B x)/(A x*B x*L^2)) x := by
  dsimp only
  have h := proportional a b c d x hd hδ
  rw [ratio_at h hB]
  exact (stationary_primitive c d _ x hd hB).congr_deriv
    (direct_weight _ _ _ _ _ _ h hB hr (sub_ne_zero.2 h₁.symm) hL)

/-- The reciprocal argument is held constant too; no logarithm identity on a cut is used. -/
theorem mobius_stationary_reciprocal (ℓ : F → F) (a b c d k x : F)
    (hd : d ≠ 0) (hδ : mobiusDeterminant a b c d = 0) (hB : mobiusLinear c d x ≠ 0)
    (hr : b/d ≠ 0) (h₁ : b/d ≠ 1) (hL : ℓ (b/d) ≠ 0) :
    let r := b/d
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let v := -k/(r*(r-1)*ℓ r)+k*ℓ (1-r⁻¹)/(r*(ℓ r)^2)
    let L := ℓ (A x/B x)
    HasDerivAt (fun t => -v/(d*B t))
      (-k/(A x*(A x-B x)*L)+k*ℓ (1-B x/A x)/(A x*B x*L^2)) x := by
  dsimp only
  have h := proportional a b c d x hd hδ
  rw [ratio_at h hB, inverse_ratio_at h hB]
  exact (stationary_primitive c d _ x hd hB).congr_deriv
    (reciprocal_weight _ _ _ _ _ _ h hB hr (sub_ne_zero.2 h₁) hL)

end

end OSR.RubiExtension.Logarithms
