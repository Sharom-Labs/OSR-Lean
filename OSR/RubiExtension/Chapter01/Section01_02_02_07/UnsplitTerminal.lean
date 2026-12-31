module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicDenominator
public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitTerminal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.RubiExtension.Toolkit.CubicHermiteReduction

@[expose] public section

/-! # The real reciprocal chart with a conjugate pair

The real quadratic denominator factor remains whole. Only old infinity
can leave an ordinary simple pole. The residual uses the existing real
cubic charts, not the real part of a complex special function.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Polynomial
open OSR.RubiExtension.Trinomials
open OSR.RubiExtension.Trinomials.CubicDenominator
open scoped BigOperators

noncomputable section

private theorem reduce_unsplit {q r α β : ℝ} (hq : q ≠ 0) (hr : r ≠ 0) (hβ : β ≠ 0)
    (n : Fin 3 → ℕ) (N : Polynomial ℝ) :
    ∃ (B : ℝ → ℝ) (h₀ h₁ h₂ : ℝ), ∀ {u : ℝ} (_hu : u ≠ 0)
      (_hp : 0 < CubicChart.cubic q r α β u),
      HasDerivAt (fun v => B v * Real.sqrt (CubicChart.cubic q r α β v))
        ((N.eval u / (∏ i, (factors r α β i).eval u ^ n i) - (h₀+h₁*u+h₂/u)) /
          Real.sqrt (CubicChart.cubic q r α β u)) u := by
  let F := CubicPolynomial.curve q r α β
  let q₀ := -q*r*(α^2+β^2)
  let q₁ := q*(α^2+β^2+2*r*α)
  let q₂ := -q*(2*α+r)
  have hf : F = C q₀ + C q₁*X + C q₂*X^2 + C q*X^3 := curve_in_power_basis q r α β
  obtain ⟨hS,hMonic,hPair,hCases⟩ := factor_data hq hr hβ
  have hCase (i : Fin 3) : factors r α β i ∣ F ∨
      Squarefree (factors r α β i) ∧ IsCoprime F (factors r α β i) := by
    by_cases hi : i = 2
    · exact Or.inr (by simpa only [hi, ite_eq_left] using hCases i)
    · exact Or.inl (by simpa only [ite_eq_right hi] using hCases i)
  obtain ⟨B,h₀,h₁,R,hR,hDeriv⟩ := hermite_reduce_cubic_rational_uniform (s := Finset.univ)
    hq (fun i _ => hMonic i) (by simpa using hPair) n N (hf ▸ hS) (fun i _ => hf ▸ hCase i)
  obtain ⟨h₂,hResidue⟩ := collapse_reciprocal_poles (c := q) R
    (fun i j => hf.symm ▸ hR i (Finset.mem_univ i) j)
  refine ⟨B,h₀,h₁,h₂,?_⟩
  intro u hu hp
  let Y (v : ℝ) := Real.sqrt (CubicChart.cubic q r α β v)
  have heval (v : ℝ) : F.eval v = CubicChart.cubic q r α β v := CubicPolynomial.eval_curve q r α β v
  have hY : Y u ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hYsq : Y u ^ 2 = F.eval u := by rw [heval]; exact Real.sq_sqrt hp.le
  have hYderiv : HasDerivAt Y (F.derivative.eval u / (2*Y u)) u := by
    have hv := (F.hasDerivAt u).sqrt (show F.eval u ≠ 0 by rw [heval]; exact hp.ne')
    simpa only [heval] using hv
  have hVal : Y u ^ 2 = q₀+q₁*u+q₂*u^2+q*u^3 := by
    rw [hYsq, hf]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hDY : HasDerivAt Y ((q₁+2*q₂*u+3*q*u^2)/(2*Y u)) u := by
    refine hYderiv.congr_deriv ?_
    rw [hf]
    simp [derivative_add, derivative_mul, derivative_X_pow]
    ring
  obtain ⟨_,h⟩ := hDeriv (fun i _ => factors_eval_ne_zero hu hY (by rw [hYsq, heval]) i)
  specialize h hY hVal hDY
  rw [hResidue] at h
  exact h

/-- The optional third-kind term is used only when the reduction returns
nonzero residue. A zero coefficient in front of a cut head is not needed. -/
def unsplitResidual (q r α β h₀ h₁ h₂ : ℝ) (J : ℝ → ℝ) (v : ℝ) : ℝ :=
  let k := CubicChart.modulus q r α β
  let b := CubicChart.orientation q * CubicChart.distance r α β
  let g := CubicChart.scale q r α β
  let θ := CubicLegendre.amplitude (Real.sqrt ((v-r)/b))
  (b/g)*((h₀+r*h₁)*CubicLegendre.first k θ + b*h₁*CubicLegendre.second k θ +
    (if h₂ = 0 then 0 else (h₂/b)*J θ))

def unsplitPoleChoice (q r α β h₂ : ℝ) (J : ℝ → ℝ) : Prop :=
  let k := CubicChart.modulus q r α β
  let ψ := (0-r) / (CubicChart.orientation q * CubicChart.distance r α β)
  h₂ = 0 ∨ (ψ = -1 ∧ J = CubicLegendre.minusOne k) ∨ (ψ = 1 ∧ J = CubicLegendre.plusOne k) ∨
    (ψ < 0 ∧ ψ ≠ -1 ∧ J = CubicLegendre.negative k ψ) ∨
    (0 < ψ ∧ ψ ≠ 1 ∧ J = CubicLegendre.positive k ψ)

private theorem unsplit_residual_terminal {q r α β h₀ h₁ h₂ u : ℝ} (hq : q ≠ 0) (hr : r ≠ 0)
    (hβ : β ≠ 0) (hu : u ≠ 0) (hp : 0 < CubicChart.cubic q r α β u) :
    ∃ J, unsplitPoleChoice q r α β h₂ J ∧ HasDerivAt (unsplitResidual q r α β h₀ h₁ h₂ J)
      ((h₀+h₁*u+h₂/u)/Real.sqrt (CubicChart.cubic q r α β u)) u := by
  by_cases hz : h₂ = 0
  · refine ⟨fun _ => 0, Or.inl hz, ?_⟩
    rw [hz, zero_div, add_zero]
    convert CubicChart.positive_sheet_polynomial (h₀ := h₀) (h₁ := h₁) hq hβ hp using 1
    funext v
    simp [unsplitResidual]
  · obtain ⟨J,hJ,h⟩ := CubicChart.positive_sheet_with_pole
      (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) (v := 0) hq hβ hp (Ne.symm hr) hu
    refine ⟨J,Or.inr hJ,?_⟩
    simp only [sub_zero] at h
    convert h using 1
    funext v
    simp [unsplitResidual, hz]

/-- The receiving conjugate-pair terminal in the reciprocal coordinate.
The same Hermite correction and residue work throughout the regular chart. -/
theorem real_unsplit_cubic_terminal {q r α β : ℝ} (hq : q ≠ 0) (hr : r ≠ 0) (hβ : β ≠ 0)
    (n : Fin 3 → ℕ) (N : Polynomial ℝ) :
    let Y := fun v => Real.sqrt (CubicChart.cubic q r α β v)
    ∃ (B : ℝ → ℝ) (h₀ h₁ h₂ : ℝ), ∀ {u : ℝ}, u ≠ 0 → 0 < CubicChart.cubic q r α β u →
      ∃ (J : ℝ → ℝ), unsplitPoleChoice q r α β h₂ J ∧
        HasDerivAt (fun v => B v * Y v + unsplitResidual q r α β h₀ h₁ h₂ J v)
          ((N.eval u / (∏ i, (factors r α β i).eval u ^ n i)) / Y u) u := by
  intro Y
  obtain ⟨B,h₀,h₁,h₂,hB⟩ := reduce_unsplit hq hr hβ n N
  refine ⟨B,h₀,h₁,h₂,fun hu hp => ?_⟩
  obtain ⟨J,hJ,hF⟩ := unsplit_residual_terminal (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hq hr hβ hu hp
  refine ⟨J,hJ,((hB hu hp).fun_add hF).congr_deriv ?_⟩
  change (_ - _) / Y _ + _ / Y _ = _
  rw [← add_div, sub_add_cancel]

/-- Compose one shared rational-weight reduction and the real conjugate-pair
terminal with the original quartic source. -/
theorem real_unsplit_reciprocal_terminal {a b c d e x q r α β : ℝ}
    (w : ℝ → ℝ) (m j k : ℤ) (he : e ≠ 0) (hx : x ≠ 0)
    (hD : 0 < linear d e (x ^ 2)) (hT : 0 < quadratic a b c (x ^ 2))
    (hq : q ≠ 0) (hr : r ≠ 0) (hβ : β ≠ 0)
    (hcurve : ∀ v, cubic a b c d e v = CubicChart.cubic q r α β v)
    (n : Fin 3 → ℕ) (N : Polynomial ℝ)
    (hweight : let u := reciprocalCoordinate d e x
      N.eval u / (∏ i, (factors r α β i).eval u ^ n i) = sourceMultiplier a b c d e w m j k x) :
    let u := reciprocalCoordinate d e x
    let σ := reciprocalSheet FieldInterpretation.real a b c d e x
    let Y := fun v => Real.sqrt (CubicChart.cubic q r α β v)
    ∃ (B : ℝ → ℝ) (h₀ h₁ h₂ : ℝ) (J : ℝ → ℝ), unsplitPoleChoice q r α β h₂ J ∧
      HasDerivAt (fun v => (Y u/σ) *
        (B (reciprocalCoordinate d e v) * Y (reciprocalCoordinate d e v) +
          unsplitResidual q r α β h₀ h₁ h₂ J (reciprocalCoordinate d e v)))
        (poweredSource PowerExtension.real a b c d e w m j k x) x := by
  let L := InterpretationLaws.real
  let u := reciprocalCoordinate d e x
  let σ := reciprocalSheet FieldInterpretation.real a b c d e x
  let Y := fun v => Real.sqrt (CubicChart.cubic q r α β v)
  have hd := (L.root_of_pos (u := linear d e (x ^ 2)) hD).1
  have ht := (L.root_of_pos (u := quadratic a b c (x ^ 2)) hT).1
  have hrD := L.root_ne_zero hd hD.ne'
  have hrT := L.root_ne_zero ht hT.ne'
  have hu : u ≠ 0 := inv_ne_zero hD.ne'
  have hσ : σ ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (mul_ne_zero hx hrD) hrT)
  have hσsq : σ ^ 2 = CubicChart.cubic q r α β u := by
    exact (square_reciprocal_sheet he hD.ne' (L.root_sq _ hd) (L.root_sq _ ht)).trans (hcurve u)
  have hp : 0 < CubicChart.cubic q r α β u := hσsq ▸ sq_pos_of_ne_zero hσ
  obtain ⟨B,h₀,h₁,h₂,hG⟩ := real_unsplit_cubic_terminal hq hr hβ n N
  obtain ⟨J,hJ,ht'⟩ := hG hu hp
  have hW := (ht'.const_mul (Y u/σ)).congr_deriv (g' := sourceMultiplier a b c d e w m j k x / σ) (by
    change (Y u / σ) * (_ / Y u) = _
    rw [hweight]
    have hy : Y u ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp)
  exact ⟨B,h₀,h₁,h₂,J,hJ,from_reciprocal_terminal L w m j k he hx hd ht (Or.inl hD) (Or.inl hT) hW⟩

end
end OSR.RubiExtension.QuarticQuotients
