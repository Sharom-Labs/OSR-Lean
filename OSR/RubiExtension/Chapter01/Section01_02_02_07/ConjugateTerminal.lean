module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ConjugateNormalization
public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ReciprocalFraction
public import OSR.RubiExtension.Chapter01.Section01_02_02_07.UnsplitTerminal

@[expose] public section

/-! # Polynomial-weight terminal for the genuine real conjugate pair -/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit Polynomial
open OSR.RubiExtension.Trinomials
open OSR.RubiExtension.Trinomials.CubicDenominator
open scoped BigOperators

noncomputable section

/-- The actual homogeneous quadratic has the same scale as the cubic,
with the reciprocal linear factor and `e³` removed. -/
private theorem real_conjugate_fraction {ν : ℕ} (p : Fin (ν+1) → ℝ) (m j k : ℤ)
    {a b c d e q r α β x : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (hr : r = 1/d)
    (hcurve : ∀ v, cubic a b c d e v = CubicChart.cubic q r α β v)
    (hx : x ≠ 0) (hD : linear d e (x^2) ≠ 0) :
    let u := reciprocalCoordinate d e x
    let M := m + (ν : ℤ) + 2*k
    let order := orders m (j + (ν : ℤ)) k
    let h := -((-d)^m * (q*e^3/(-d))^k)/(2*e*e^M)
    let G := factors r α β
    let N := fractionNumerator Finset.univ G order (C h * homogeneousNumerator p d e)
    N.eval u / (∏ i, (G i).eval u ^ (-(order i)).toNat) =
      sourceMultiplier a b c d e (coefficientsPolynomial p).eval m j k x := by
  intro u M order h G N
  have hu : u ≠ 0 := inv_ne_zero hD
  have hL : 1-d*u = (-d)*(u-r) := by rw [hr]; field_simp; ring
  have hL₀ : 1-d*u ≠ 0 := by
    have heq : x^2 = (1-d*u)/(e*u) := (inverse_linear (t := x^2) he hD).symm
    intro hz
    rw [hz, zero_div] at heq
    exact pow_ne_zero 2 hx heq
  have hQ : homogeneousQuadratic a b c (1-d*u) (e*u) = (q*e^3/(-d))*((u-α)^2+β^2) := by
    have hcurve' := hcurve u
    unfold cubic CubicChart.cubic at hcurve'
    have hg : (1-d*u)*homogeneousQuadratic a b c (1-d*u) (e*u) =
        (1-d*u)*((q*e^3/(-d))*((u-α)^2+β^2)) := by
      calc
        _ = (q*(u-r)*((u-α)^2+β^2))*e^3 := by
          rw [← hcurve']
          unfold homogeneousQuadratic
          field_simp
        _ = _ := by rw [hL]; field_simp
    exact mul_left_cancel₀ hL₀ hg
  rw [show ∏ i, (G i).eval u ^ (-(order i)).toNat =
      ∏ i ∈ (Finset.univ : Finset (Fin 3)), (G i).eval u ^ (-(order i)).toNat from rfl]
  rw [show N = fractionNumerator Finset.univ G order (C h * homogeneousNumerator p d e) from rfl,
    evaluate_fractionNumerator]
  change 1 - d*reciprocalCoordinate d e x = _ at hL
  change homogeneousQuadratic a b c (1-d*reciprocalCoordinate d e x) (e*reciprocalCoordinate d e x) = _ at hQ
  rw [reciprocal_factored_multiplier p m j k he hD hL hQ]
  simp only [G, order, factors, orders, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eval_sub, eval_X, eval_C, CubicPolynomial.eval_branch]
  congr 3
  ring

/-- A finite polynomial weight and arbitrary signed integer shifts close
on the real conjugate-pair chart, with the appropriate third-kind choice. -/
theorem real_conjugate_weighted_terminal {ν : ℕ} (p : Fin (ν+1) → ℝ) (m j k : ℤ)
    {a b c d e x : ℝ} (hc : 0 < c) (hΔ : b^2 < 4*a*c) (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0)
    (hD : 0 < linear d e (x^2)) (hT : 0 < quadratic a b c (x^2)) :
    let τ := CubicNormalization.anchor d e
    let q := -d * CubicNormalization.quad a b c τ / e
    let r := 1/d
    let α := CubicNormalization.center a b c τ / e
    let β := CubicNormalization.height a b c τ / e
    let u := reciprocalCoordinate d e x
    let σ := reciprocalSheet FieldInterpretation.real a b c d e x
    let Y := fun v => Real.sqrt (CubicChart.cubic q r α β v)
    ∃ (B : ℝ → ℝ) (h₀ h₁ h₂ : ℝ) (J : ℝ → ℝ), unsplitPoleChoice q r α β h₂ J ∧
      HasDerivAt (fun v => (Y u/σ) *
        (B (reciprocalCoordinate d e v) * Y (reciprocalCoordinate d e v) +
          unsplitResidual q r α β h₀ h₁ h₂ J (reciprocalCoordinate d e v)))
        (poweredSource PowerExtension.real a b c d e (coefficientsPolynomial p).eval m j k x) x := by
  intro τ q r α β
  obtain ⟨hq,hr,hβ,hcurve⟩ := normalize_real_conjugate hc hΔ hd he
  exact real_unsplit_reciprocal_terminal (coefficientsPolynomial p).eval m j k he hx hD hT hq hr hβ hcurve
    (fun i => (-(orders m (j + (ν : ℤ)) k i)).toNat) _
    (real_conjugate_fraction p m j k hd he rfl hcurve hx hD.ne')

end
end OSR.RubiExtension.QuarticQuotients
