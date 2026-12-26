module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.ScaledPolynomialCuts

@[expose] public section

/-! # Normalizing a binomial by its monomial term -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Differentiating `d + e x^n = e x^n (1 + (d/e)x^(-n))` logarithmically.
The powers and both sides are interpreted on their domains, not by distributing a principal power. -/
theorem logarithmic_derivative_binomial_normalization {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {x n d e : 𝕜} (hx : P.powDefined x n) (he : e ≠ 0)
    (hu : d + e * P.pow x n ≠ 0) (hv : 1 + d * P.pow x (-1 * n) * e⁻¹ ≠ 0) :
    P.powDefined x (-1 * n) ∧ P.powDefined x (n + -1) ∧ P.powDefined x (-1 * n + -1) ∧
      (e * (n * P.pow x (n + -1))) * (d + e * P.pow x n)⁻¹ = n * x⁻¹ +
        (d * ((-1 * n) * P.pow x (-1 * n + -1)) * e⁻¹) * (1 + d * P.pow x (-1 * n) * e⁻¹)⁻¹ := by
  have x0 := L.pow.ne_zero _ _ hx
  let a := PowerEquals.self hx
  let b := PowerEquals.int L x0 (-1)
  have hn := (a.zpow L (-1)).congr (b := -1 * n) (by push_cast; ring)
  have h1 := (b.add L a).congr (b := n + -1) (by push_cast; ring)
  have h2 := (b.add L hn).congr (b := -1 * n + -1) (by push_cast; ring)
  have ha := a.ne_zero L
  refine ⟨hn.1, h1.1, h2.1, logarithmic_derivative_xPower_mul hu hv x0 ?_⟩
  rw [h1.2, h2.2, hn.2]
  simp only [zpow_neg_one]
  generalize P.pow x n = y at ha ⊢
  field_simp [ha, he, x0]
  ring

/-- A normalized reciprocal power either varies or is a single safe value. -/
theorem binomial_normalization_varies_or_off_cut {E : HeadInterpretation ℂ} {t n d e : ℂ}
    (hn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v n)
    (hc : n ≠ 0 ∨ 1 + d * e⁻¹ ∈ Complex.slitPlane) :
    (HasNonzeroDerivativeNear t fun w => 1 + d * (PowerExtension.complexWithHeads E).pow w (-1 * n) * e⁻¹) ∨
      ∀ᶠ w in 𝓝 t, 1 + d * (PowerExtension.complexWithHeads E).pow w (-1 * n) * e⁻¹ ∈ Complex.slitPlane := by
  have L := InterpretationLaws.complexWithHeads E
  by_cases h : n = 0
  · subst n
    refine .inr (.of_forall fun _ => ?_)
    simpa [PowerExtension.complexWithHeads] using hc.resolve_left (by simp)
  · have hp := hn.mono fun w hw =>
      (((PowerEquals.self hw).zpow L (-1)).congr (b := -1 * n) (by push_cast; ring)).1
    have hv := hasNonzeroDerivativeNear_power (E := E) (n := -1 * n) (by simpa using h) hp
    rcases normalized_monomial_varies_or_off_cut (b := d * e⁻¹) hv with hv | hc'
    · exact .inl (hv.congr fun _ => by ring)
    · exact .inr (hc'.mono fun w hw => by convert hw using 1; ring)

end OSR.Toolkit
