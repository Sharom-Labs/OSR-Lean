module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitTerminal
public import OSR.RubiExtension.Toolkit.ComplexLegendreEndpoint
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # The regular complex endpoint of the signed reciprocal chart -/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Polynomial Filter
open scoped Topology BigOperators

noncomputable section

/-- At the old centre the affine Legendre coordinate has a double zero.
Use its *signed* square root, scaled from `x / Sqrt[D(x²)]`, and apply the
shared endpoint at zero. The rational presentation must have dropped the
zero-multiplicity factor at the old centre. -/
theorem complex_weighted_center {ι : Type} (poles : Finset ι) (ρ : ι → ℂ) (n : ι → ℕ)
    (N : Polynomial ℂ) (w : ℂ → ℂ) (m j k : ℤ) {a b c d e δ μ κ : ℂ}
    (he : e ≠ 0) (hμ : μ^2 * d * δ = -e)
    (hD : FieldInterpretation.complex.rootDefined d 2)
    (hDp : PowerExtension.complex.powDefined d (2⁻¹ + ((j-1 : ℤ) : ℂ)))
    (hTp : PowerExtension.complex.powDefined a (2⁻¹ + ((k-1 : ℤ) : ℂ)))
    (hT : FieldInterpretation.complex.rootDefined a 2) (hk₀ : κ ≠ 0) (hk₁ : κ ≠ 1)
    (hinj : Set.InjOn ρ ↑poles) (hρ : ∀ i ∈ poles, ρ i ≠ 0)
    (hweight : N.eval 0 / (∏ i ∈ poles, (0-ρ i)^n i) = sourceMultiplier a b c d e w m j k 0) :
    let Z (x : ℂ) := μ * conicParameter (fun v => FieldInterpretation.complex.root (linear d e (v^2)) 2) x
    let C := (2*δ*d*μ)/FieldInterpretation.complex.root a 2
    ∃ (S : ℂ → ℂ) (F E : ℂ) (R : ι → ℂ),
      HasDerivAt (fun x => C * complexSignedLegendrePrimitive poles ρ R κ S F E (Z x))
        (poweredSource PowerExtension.complex a b c d e w m j k 0) 0 := by
  intro Z C
  let L := InterpretationLaws.complex
  let P := PowerExtension.complex
  let I := FieldInterpretation.complex
  let g (v : ℂ) := I.root (linear d e (v^2)) 2
  let r := I.root d 2
  let s := I.root a 2
  have hd := L.pow.ne_zero _ _ hDp
  have ha := L.pow.ne_zero _ _ hTp
  have hr : r ≠ 0 := L.root_ne_zero hD hd
  have hs : s ≠ 0 := L.root_ne_zero hT ha
  have hg₀ : g 0 = r := by simp [g,r,linear]
  have hgz : HasDerivAt (fun v : ℂ => linear d e (v^2)) 0 0 := by
    simpa [linear] using (((hasDerivAt_id (0 : ℂ)).fun_pow 2).const_mul e).const_add d
  have hg : HasDerivAt g 0 0 := by
    simpa [g,linear] using (L.hasDerivAt_root_comp hgz (by simpa [linear] using hD) (by simpa [linear] using hd)).1
  have hZ0 : Z 0 = 0 := by simp [Z,conicParameter]
  have hZ : HasDerivAt Z (μ/r) 0 := by
    show HasDerivAt (fun v => μ*(v/g v)) (μ/r) 0
    refine (((hasDerivAt_id (0 : ℂ)).fun_div hg (hg₀ ▸ hr)).const_mul μ).congr_deriv ?_
    simp only [hg₀, id_eq, mul_zero, sub_zero, one_mul]
    field_simp
  obtain ⟨S,F,E,R,_,_,h⟩ := complex_legendre_hermite_near_zero poles ρ hk₀ hk₁ hinj hρ n N
  have hF := h.self_of_nhds
  simp only [zero_pow two_ne_zero, mul_zero, sub_zero, ComplexFunctions.sqrt, Complex.one_cpow, mul_one, div_one] at hF
  have h := ((hZ0.symm ▸ hF : HasDerivAt _ _ (Z 0)).comp 0 hZ).const_mul C
  simp only [Function.comp_apply] at h
  refine ⟨S,F,E,R,h.congr_deriv ?_⟩
  rw [hZ0,hweight]
  obtain hW := weighted_elliptic L 0 d a w m j k hDp hTp
  change C * (sourceMultiplier a b c d e w m j k 0 * (μ/r)) = _
  have hratio : C * ((μ/r) * (-(2*e)⁻¹)) = (r*s)⁻¹ := by
    change (2*δ*d*μ/s)*((μ/r)*(-(2*e)⁻¹)) = (r*s)⁻¹
    field_simp [hr,hs,he]
    linear_combination -hμ
  have hW' : poweredSource P a b c d e w m j k 0 = weight m w 0 * d^j * a^k / (r*s) := by
    apply (eq_div_iff (mul_ne_zero hr hs)).2
    simpa [poweredSource,linear,quadratic,r,s] using hW
  rw [hW']
  have hsrc : sourceMultiplier a b c d e w m j k 0 =
      (weight m w 0 * d^j * a^k) * (-(2*e)⁻¹) := by
    simp [sourceMultiplier,linear,quadratic,div_eq_mul_inv]
  rw [hsrc]
  change _ = (weight m w 0 * d^j * a^k) * (r*s)⁻¹
  rw [← hratio]
  ring

end
end OSR.RubiExtension.QuarticQuotients
