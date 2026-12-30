module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import OSR.Toolkit.LogarithmRatios
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section

/-! # A quotient of logarithms of fractional linear functions -/

namespace OSR.RubiExtension.Logarithms

variable {K : Type} [Field K]

def mobiusLinear (a b x : K) : K := a+b*x

def mobiusDeterminant (a b c d : K) : K := b*c-a*d

section Calculus

variable {F : Type} [RCLike F]

private theorem ratio_derivative (a b c d x : F) (hB : mobiusLinear c d x ≠ 0) :
    HasDerivAt (fun t => mobiusLinear a b t/mobiusLinear c d t)
      (mobiusDeterminant a b c d/(mobiusLinear c d x)^2) x := by
  simpa only [mobiusLinear, mobiusDeterminant, sub_eq_add_neg, div_eq_mul_inv] using
    (OSR.Toolkit.hasStrictDerivAt_linear_div_linear a b (c := c) (d := d) hB).hasDerivAt

private theorem varying_direct {ℓ : F → F} (a b c d k x : F)
    (hA : mobiusLinear a b x ≠ 0) (hB : mobiusLinear c d x ≠ 0)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (h₁ : mobiusLinear c d x-mobiusLinear a b x ≠ 0)
    (hL : ℓ (mobiusLinear a b x/mobiusLinear c d x) ≠ 0)
    (dL : HasDerivAt ℓ (mobiusLinear a b x/mobiusLinear c d x)⁻¹
      (mobiusLinear a b x/mobiusLinear c d x))
    (dN : HasDerivAt ℓ (1-mobiusLinear a b x/mobiusLinear c d x)⁻¹
      (1-mobiusLinear a b x/mobiusLinear c d x)) :
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let L := fun t => ℓ (A t/B t)
    let N := fun t => ℓ (1-A t/B t)
    HasDerivAt (fun t => -k*N t/(mobiusDeterminant a b c d*L t))
      (k/(B x*(B x-A x)*L x)+k*N x/(A x*B x*(L x)^2)) x := by
  dsimp only
  let A := mobiusLinear a b
  let B := mobiusLinear c d
  let δ := mobiusDeterminant a b c d
  let L := fun t => ℓ (A t/B t)
  let N := fun t => ℓ (1-A t/B t)
  have du := ratio_derivative a b c d x hB
  have vL : HasDerivAt L (δ/(A x*B x)) x := by
    apply (dL.comp x du).congr_deriv
    change (A x/B x)⁻¹*(δ/(B x)^2) = δ/(A x*B x)
    field_simp
  have vN : HasDerivAt N (-δ/(B x*(B x-A x))) x := by
    apply (dN.comp x (du.const_sub 1)).congr_deriv
    change (1-A x/B x)⁻¹ * -(δ/(B x)^2) = _
    rw [show 1-A x/B x = (B x-A x)/B x by rw [sub_div, div_self hB]]
    field_simp [hB, h₁]
  have hp := ((vN.const_mul (-k)).div (vL.const_mul δ) (mul_ne_zero hδ hL))
  apply hp.congr_deriv
  change ((-k*(-δ/(B x*(B x-A x))))*(δ*L x)-(-k*N x)*(δ*(δ/(A x*B x))))/
      (δ*L x)^2 = k/(B x*(B x-A x)*L x)+k*N x/(A x*B x*(L x)^2)
  change L x ≠ 0 at hL
  generalize L x = l at hL ⊢
  generalize N x = n
  change A x ≠ 0 at hA
  change B x ≠ 0 at hB
  change B x-A x ≠ 0 at h₁
  change δ ≠ 0 at hδ
  field_simp [hA, hB, h₁, hδ, hL]
  ring

private theorem varying_reciprocal {ℓ : F → F} (a b c d k x : F)
    (hA : mobiusLinear a b x ≠ 0) (hB : mobiusLinear c d x ≠ 0)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (h₁ : mobiusLinear a b x-mobiusLinear c d x ≠ 0)
    (hL : ℓ (mobiusLinear a b x/mobiusLinear c d x) ≠ 0)
    (dL : HasDerivAt ℓ (mobiusLinear a b x/mobiusLinear c d x)⁻¹
      (mobiusLinear a b x/mobiusLinear c d x))
    (dN : HasDerivAt ℓ (1-mobiusLinear c d x/mobiusLinear a b x)⁻¹
      (1-mobiusLinear c d x/mobiusLinear a b x)) :
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let L := fun t => ℓ (A t/B t)
    let N := fun t => ℓ (1-B t/A t)
    HasDerivAt (fun t => -k*N t/(mobiusDeterminant a b c d*L t))
      (-k/(A x*(A x-B x)*L x)+k*N x/(A x*B x*(L x)^2)) x := by
  dsimp only
  let A := mobiusLinear a b
  let B := mobiusLinear c d
  let δ := mobiusDeterminant a b c d
  let L := fun t => ℓ (A t/B t)
  let N := fun t => ℓ (1-B t/A t)
  have du := ratio_derivative a b c d x hB
  have dv := (ratio_derivative c d a b x hA).congr_deriv (by
    change mobiusDeterminant c d a b/(A x)^2 = -δ/(A x)^2
    rw [show mobiusDeterminant c d a b = -δ by unfold δ mobiusDeterminant; ring])
  have vL : HasDerivAt L (δ/(A x*B x)) x := by
    apply (dL.comp x du).congr_deriv
    change (A x/B x)⁻¹*(δ/(B x)^2) = δ/(A x*B x)
    field_simp
  have vN : HasDerivAt N (δ/(A x*(A x-B x))) x := by
    apply (dN.comp x (dv.const_sub 1)).congr_deriv
    change (1-B x/A x)⁻¹ * -(-δ/(A x)^2) = _
    rw [show 1-B x/A x = (A x-B x)/A x by rw [sub_div, div_self hA]]
    field_simp [hA, h₁]
  have hp := ((vN.const_mul (-k)).div (vL.const_mul δ) (mul_ne_zero hδ hL))
  apply hp.congr_deriv
  change ((-k*(δ/(A x*(A x-B x))))*(δ*L x)-(-k*N x)*(δ*(δ/(A x*B x))))/
      (δ*L x)^2 = -k/(A x*(A x-B x)*L x)+k*N x/(A x*B x*(L x)^2)
  change L x ≠ 0 at hL
  generalize L x = l at hL ⊢
  generalize N x = n
  change A x ≠ 0 at hA
  change B x ≠ 0 at hB
  change A x-B x ≠ 0 at h₁
  change δ ≠ 0 at hδ
  field_simp [hA, hB, h₁, hδ, hL]
  ring

end Calculus

private theorem direct_domains {A B : K} (hu : A/B ≠ 0) (hv : 1-A/B ≠ 0) :
    A ≠ 0 ∧ B ≠ 0 ∧ B-A ≠ 0 ∧ A/B ≠ 1 := by
  obtain ⟨ha,hb⟩ := div_ne_zero_iff.1 hu
  have hd : A/B ≠ 1 := fun he => hv (by rw [he,sub_self])
  exact ⟨ha,hb,sub_ne_zero.2 (fun he => hd (by rw [he,div_self ha])),hd⟩

private theorem reciprocal_domains {A B : K} (hu : A/B ≠ 0) (hv : 1-B/A ≠ 0) :
    A ≠ 0 ∧ B ≠ 0 ∧ A-B ≠ 0 ∧ A/B ≠ 1 := by
  obtain ⟨ha,hb⟩ := div_ne_zero_iff.1 hu
  have hd : A ≠ B := fun he => hv (by rw [he,div_self hb,sub_self])
  exact ⟨ha,hb,sub_ne_zero.2 hd,fun h => hd (by simpa using (div_eq_iff hb).1 h)⟩

theorem real_log_nonzero_of_pos {u : ℝ} (h : 0 < u) (hu : u ≠ 1) : Real.log u ≠ 0 := by
  intro he; apply hu
  rw [← Real.exp_log h, he, Real.exp_zero]

theorem complex_log_nonzero_of_ne {u : ℂ} (h : u ≠ 0) (hu : u ≠ 1) : Complex.log u ≠ 0 := by
  intro he; apply hu
  rw [← Complex.exp_log h, he, Complex.exp_zero]

/-- The real direct quotient is read on the domain of the two written logs. -/
theorem rubiExtension03_06MobiusLogQuotient_holds_real (a b c d k x : ℝ)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : 0 < mobiusLinear a b x/mobiusLinear c d x)
    (hv : 0 < 1-mobiusLinear a b x/mobiusLinear c d x) :
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let L := fun t => Real.log (A t/B t)
    let N := fun t => Real.log (1-A t/B t)
    HasDerivAt (fun t => -k*N t/(mobiusDeterminant a b c d*L t))
      (k/(B x*(B x-A x)*L x)+k*N x/(A x*B x*(L x)^2)) x := by
  obtain ⟨ha,hb,h₁,hu₁⟩ := direct_domains hu.ne' hv.ne'
  exact varying_direct a b c d k x ha hb hδ h₁ (real_log_nonzero_of_pos hu hu₁)
    (Real.hasDerivAt_log hu.ne') (Real.hasDerivAt_log hv.ne')

/-- On the complex source domain the original logarithms are not split. -/
theorem rubiExtension03_06MobiusLogQuotient_holds_complex (a b c d k x : ℂ)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : mobiusLinear a b x/mobiusLinear c d x ∈ Complex.slitPlane)
    (hv : 1-mobiusLinear a b x/mobiusLinear c d x ∈ Complex.slitPlane) :
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let L := fun t => Complex.log (A t/B t)
    let N := fun t => Complex.log (1-A t/B t)
    HasDerivAt (fun t => -k*N t/(mobiusDeterminant a b c d*L t))
      (k/(B x*(B x-A x)*L x)+k*N x/(A x*B x*(L x)^2)) x := by
  have hu0 := Complex.slitPlane_ne_zero hu
  obtain ⟨ha,hb,h₁,hu₁⟩ := direct_domains hu0 (Complex.slitPlane_ne_zero hv)
  exact varying_direct a b c d k x ha hb hδ h₁ (complex_log_nonzero_of_ne hu0 hu₁)
    (Complex.hasDerivAt_log hu) (Complex.hasDerivAt_log hv)

/-- The reciprocal numerator uses `1-B/A`; the denominator keeps `Log[A/B]`. -/
theorem rubiExtension03_06MobiusLogQuotientReciprocal_holds_real (a b c d k x : ℝ)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : 0 < mobiusLinear a b x/mobiusLinear c d x)
    (hv : 0 < 1-mobiusLinear c d x/mobiusLinear a b x) :
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let L := fun t => Real.log (A t/B t)
    let N := fun t => Real.log (1-B t/A t)
    HasDerivAt (fun t => -k*N t/(mobiusDeterminant a b c d*L t))
      (-k/(A x*(A x-B x)*L x)+k*N x/(A x*B x*(L x)^2)) x := by
  obtain ⟨ha,hb,h₁,hu₁⟩ := reciprocal_domains hu.ne' hv.ne'
  exact varying_reciprocal a b c d k x ha hb hδ h₁ (real_log_nonzero_of_pos hu hu₁)
    (Real.hasDerivAt_log hu.ne') (Real.hasDerivAt_log hv.ne')

/-- The complex reciprocal rule makes no `Log[1/u] = -Log[u]` rewrite. -/
theorem rubiExtension03_06MobiusLogQuotientReciprocal_holds_complex (a b c d k x : ℂ)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : mobiusLinear a b x/mobiusLinear c d x ∈ Complex.slitPlane)
    (hv : 1-mobiusLinear c d x/mobiusLinear a b x ∈ Complex.slitPlane) :
    let A := mobiusLinear a b
    let B := mobiusLinear c d
    let L := fun t => Complex.log (A t/B t)
    let N := fun t => Complex.log (1-B t/A t)
    HasDerivAt (fun t => -k*N t/(mobiusDeterminant a b c d*L t))
      (-k/(A x*(A x-B x)*L x)+k*N x/(A x*B x*(L x)^2)) x := by
  have hu0 := Complex.slitPlane_ne_zero hu
  obtain ⟨ha,hb,h₁,hu₁⟩ := reciprocal_domains hu0 (Complex.slitPlane_ne_zero hv)
  exact varying_reciprocal a b c d k x ha hb hδ h₁ (complex_log_nonzero_of_ne hu0 hu₁)
    (Complex.hasDerivAt_log hu) (Complex.hasDerivAt_log hv)

end OSR.RubiExtension.Logarithms
