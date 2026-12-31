module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ReciprocalWritten
public import OSR.RubiExtension.Chapter01.Section01_02_02_07.UnsplitTerminal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Principal-sheet receivers for the written cubic handoff

The exact weight is passed as a polynomial fraction. Split and unsplit
curves use the same Hermite reducer, with the shared real or complex
Legendre terminals on their respective charts.
-/
namespace OSR.RubiExtension.QuarticQuotients.WrittenReciprocal

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Polynomial
open scoped BigOperators

noncomputable section

private theorem split_derivative {K : Type} [RCLike K] (q r s t u : K) :
    HasDerivAt (fun v => q*((v-r)*(v-s)*(v-t)))
      (q*((u-s)*(u-t)+(u-r)*(u-t)+(u-r)*(u-s))) u := by
  have h (a : K) : HasDerivAt (fun v => v-a) 1 u := (hasDerivAt_id u).sub_const a
  refine ((((h r).fun_mul (h s)).fun_mul (h t)).const_mul q).congr_deriv ?_
  ring

/-- The positive-sheet primitive received from the real split cubic. -/
theorem real_split_cubic_receiver {ι : Type} {s : Finset ι} {ρ : ι → ℝ} {a b c q u : ℝ}
    (hab : a < b) (hbc : b < c) (hq : q ≠ 0) (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j)
    (n : ι → ℕ) (N : Polynomial ℝ) (hp : 0 < q*((u-a)*(u-b)*(u-c))) (hu : ∀ i ∈ s, u ≠ ρ i) :
    let Y (v : ℝ) := Real.sqrt (q*((v-a)*(v-b)*(v-c)))
    ∃ (B : ℝ → ℝ) (A E : ℝ) (C : ι → ℝ),
      let ordinary := s.filter fun i => ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
      HasDerivAt (fun v => B v * Y v + realSplitCubicPrimitive ordinary ρ C a b c q u (Y u) A E v)
        ((N.eval u / ∏ i ∈ s, (u-ρ i)^n i) / Y u) u := by
  intro Y
  obtain ⟨B,A,E,C,h⟩ := real_split_cubic_hermite_primitive_uniform hab hbc hq hρ n N
  have hy : HasDerivAt Y (q*((u-b)*(u-c)+(u-a)*(u-c)+(u-a)*(u-b))/(2*Y u)) u :=
    (split_derivative q a b c u).sqrt hp.ne'
  exact ⟨B,A,E,C,(h (Y := Y) (x := u) (Real.sqrt_ne_zero'.2 hp) (Real.sq_sqrt hp.le) hy hu).2⟩

/-- The principal-sheet primitive received from the complex split cubic.
The three Legendre cut tests are independent of the cubic sheet test. -/
theorem complex_split_cubic_receiver {ι : Type} {s : Finset ι} {ρ : ι → ℂ} {a b c q u : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : q ≠ 0) (hρ : Set.InjOn ρ ↑s)
    (n : ι → ℕ) (N : Polynomial ℂ) (hp : q*((u-a)*(u-b)*(u-c)) ∈ Complex.slitPlane)
    (hu : ∀ i ∈ s, u ≠ ρ i) :
    let U := cubicLegendreCoordinate a b
    let k := (b-a)/(c-a)
    let τ := fun i => U (ρ i)
    let Y (v : ℂ) := FieldInterpretation.complex.root (q*((v-a)*(v-b)*(v-c))) 2
    U u ≠ 0 → 1-U u ∈ Complex.slitPlane → 1-k*U u ∈ Complex.slitPlane →
    (∀ i ∈ s, τ i*(1-τ i)*(1-k*τ i) ≠ 0 → 1-(τ i)⁻¹*U u ∈ Complex.slitPlane) →
    ∃ (B : ℂ → ℂ) (A E : ℂ) (C : ι → ℂ),
      HasDerivAt (complexSplitCubicPrimitive s ρ C a b c q u Y B A E)
        ((N.eval u / ∏ i ∈ s, (u-ρ i)^n i) / Y u) u := by
  intro U k τ Y hU h1 hk hPi
  let L := InterpretationLaws.complex
  have hdef := InterpretationLaws.complex.rootDefined_of_powDefined_half (show PowerExtension.complex.powDefined _ 2⁻¹ from Or.inl hp)
  obtain ⟨hY,hopen⟩ := L.hasDerivAt_root_comp (split_derivative q a b c u) hdef
    (Complex.slitPlane_ne_zero hp)
  have hsq : (fun v => Y v^2) =ᶠ[nhds u] fun v => q*((v-a)*(v-b)*(v-c)) := by
    filter_upwards [hopen] with v hv using L.root_sq _ hv
  obtain ⟨B,A,E,C,_,h⟩ := complex_split_cubic_hermite_primitive hab hac hbc hq hY.differentiableAt
    hsq hρ hu n N hU h1 hk hPi
  exact ⟨B,A,E,C,h⟩

/-- Feed the principal-sheet terminal back through precisely the phase
written in the rule. The equality to the rational presentation is supplied
by the exact fraction construction, not a fitted coefficient. -/
theorem close_reciprocal_residual {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) {a b c d e x R : K} (w : K → K) (m j k : ℤ)
    (he : e ≠ 0) (hx : x ≠ 0)
    (hD : I.rootDefined (linear d e (x^2)) 2) (hT : I.rootDefined (quadratic a b c (x^2)) 2)
    (hDp : P.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K)))
    (hTp : P.powDefined (quadratic a b c (x^2)) (2⁻¹ + ((k-1 : ℤ) : K)))
    (hweight : R = sourceMultiplier a b c d e w m j k x) (G : K → K)
    (hF : I.rootDefined (cubic a b c d e (reciprocalCoordinate d e x)) 2)
    (hG : HasDerivAt G (R / I.root (cubic a b c d e (reciprocalCoordinate d e x)) 2)
      (reciprocalCoordinate d e x)) :
    HasDerivAt (fun v => chartPhase I a b c d e v * G (reciprocalCoordinate d e v))
      (poweredSource P a b c d e w m j k x) x := by
  apply pullback L w m j k he hx hD hT hDp hTp hF G
  rwa [rationalWeight_at_source w m j k he (L.pow.ne_zero _ _ hDp), ← hweight]

/-- Close the written real split rule on its squarefree cubic chart. -/
theorem real_split_written_terminal {ι : Type} {s : Finset ι} {ρ : ι → ℝ}
    {a b c d e x r₀ r₁ r₂ q : ℝ} (w : ℝ → ℝ) (m j k : ℤ)
    (he : e ≠ 0) (hx : x ≠ 0) (hD : 0 < linear d e (x^2)) (hT : 0 < quadratic a b c (x^2))
    (h₀₁ : r₀ < r₁) (h₁₂ : r₁ < r₂) (hq : q ≠ 0)
    (hcurve : ∀ v, cubic a b c d e v = q*((v-r₀)*(v-r₁)*(v-r₂)))
    (hρ : Set.Pairwise ↑s fun i l => ρ i ≠ ρ l) (n : ι → ℕ) (N : Polynomial ℝ) :
    let u := reciprocalCoordinate d e x
    let Y (v : ℝ) := Real.sqrt (q*((v-r₀)*(v-r₁)*(v-r₂)))
    0 < cubic a b c d e u → (∀ i ∈ s, u ≠ ρ i) →
    N.eval u / (∏ i ∈ s, (u-ρ i)^n i) = sourceMultiplier a b c d e w m j k x →
    ∃ (B : ℝ → ℝ) (A E : ℝ) (C : ι → ℝ),
      let ordinary := s.filter fun i => ρ i ≠ r₀ ∧ ρ i ≠ r₁ ∧ ρ i ≠ r₂
      let G (v : ℝ) := B v * Y v + realSplitCubicPrimitive ordinary ρ C r₀ r₁ r₂ q u (Y u) A E v
      HasDerivAt (fun v => chartPhase FieldInterpretation.real a b c d e v * G (reciprocalCoordinate d e v))
        (poweredSource PowerExtension.real a b c d e w m j k x) x := by
  intro u Y hF hu hW
  obtain ⟨B,A,E,C,h⟩ := real_split_cubic_receiver h₀₁ h₁₂ hq hρ n N (hcurve u ▸ hF) hu
  let L := InterpretationLaws.real
  refine ⟨B,A,E,C,?_⟩
  let G (v : ℝ) := B v * Y v +
    realSplitCubicPrimitive (s.filter fun i => ρ i ≠ r₀ ∧ ρ i ≠ r₁ ∧ ρ i ≠ r₂) ρ C r₀ r₁ r₂ q u (Y u) A E v
  refine close_reciprocal_residual L w m j k he hx
    (L.root_of_pos (u := linear d e (x^2)) hD).1 (L.root_of_pos (u := quadratic a b c (x^2)) hT).1
    (Or.inl hD) (Or.inl hT) hW G (L.root_of_pos (u := cubic a b c d e u) hF).1 ?_
  rw [hcurve u]
  exact h

/-- Close the written complex split rule using the selected principal sheet
and the actual open conditions of the receiving Legendre chart. -/
theorem complex_split_written_terminal {ι : Type} {s : Finset ι} {ρ : ι → ℂ}
    {a b c d e x r₀ r₁ r₂ q : ℂ} (w : ℂ → ℂ) (m j k : ℤ) (he : e ≠ 0) (hx : x ≠ 0)
    (hDp : PowerExtension.complex.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : ℂ)))
    (hTp : PowerExtension.complex.powDefined (quadratic a b c (x^2)) (2⁻¹ + ((k-1 : ℤ) : ℂ)))
    (h₀₁ : r₀ ≠ r₁) (h₀₂ : r₀ ≠ r₂) (h₁₂ : r₁ ≠ r₂) (hq : q ≠ 0)
    (hcurve : ∀ v, cubic a b c d e v = q*((v-r₀)*(v-r₁)*(v-r₂)))
    (hρ : Set.InjOn ρ ↑s) (n : ι → ℕ) (N : Polynomial ℂ) :
    let u := reciprocalCoordinate d e x
    let U := cubicLegendreCoordinate r₀ r₁
    let κ := (r₁-r₀)/(r₂-r₀)
    let τ := fun i => U (ρ i)
    let Y (v : ℂ) := FieldInterpretation.complex.root (q*((v-r₀)*(v-r₁)*(v-r₂))) 2
    cubic a b c d e u ∈ Complex.slitPlane → (∀ i ∈ s, u ≠ ρ i) →
    N.eval u / (∏ i ∈ s, (u-ρ i)^n i) = sourceMultiplier a b c d e w m j k x →
    U u ≠ 0 → 1-U u ∈ Complex.slitPlane → 1-κ*U u ∈ Complex.slitPlane →
    (∀ i ∈ s, τ i*(1-τ i)*(1-κ*τ i) ≠ 0 → 1-(τ i)⁻¹*U u ∈ Complex.slitPlane) →
    ∃ (B : ℂ → ℂ) (A E : ℂ) (C : ι → ℂ),
      let G := complexSplitCubicPrimitive s ρ C r₀ r₁ r₂ q u Y B A E
      HasDerivAt (fun v => chartPhase FieldInterpretation.complex a b c d e v * G (reciprocalCoordinate d e v))
        (poweredSource PowerExtension.complex a b c d e w m j k x) x := by
  intro u U κ τ Y hF hu hW hU h1 hk hPi
  obtain ⟨B,A,E,C,h⟩ := complex_split_cubic_receiver h₀₁ h₀₂ h₁₂ hq hρ n N (hcurve u ▸ hF) hu hU h1 hk hPi
  let L := InterpretationLaws.complex
  have hhalf (l : ℤ) : (2 : ℂ)⁻¹ + ((l-1 : ℤ) : ℂ) + 2⁻¹ = l := by
    push_cast
    field_simp
    ring
  have hRoot := L.rootDefined_of_powDefined_half (show PowerExtension.complex.powDefined _ 2⁻¹ from Or.inl hF)
  refine ⟨B,A,E,C,close_reciprocal_residual L w m j k he hx (L.root_of_half _ _ j hDp (hhalf j))
    (L.root_of_half _ _ k hTp (hhalf k)) hDp hTp hW _ hRoot ?_⟩
  rw [hcurve u]
  exact h

/-- Close the same written real result when the cubic has a conjugate pair;
no complex value is used as a real primitive. -/
theorem real_unsplit_written_terminal {a b c d e x q r α β : ℝ} (w : ℝ → ℝ) (m j k : ℤ)
    (he : e ≠ 0) (hx : x ≠ 0) (hD : 0 < linear d e (x^2)) (hT : 0 < quadratic a b c (x^2))
    (hq : q ≠ 0) (hr : r ≠ 0) (hβ : β ≠ 0)
    (hcurve : ∀ v, cubic a b c d e v = Trinomials.CubicChart.cubic q r α β v)
    (n : Fin 3 → ℕ) (N : Polynomial ℝ) :
    let u := reciprocalCoordinate d e x
    let Y (v : ℝ) := Real.sqrt (Trinomials.CubicChart.cubic q r α β v)
    0 < cubic a b c d e u →
    N.eval u / (∏ i, (Trinomials.CubicDenominator.factors r α β i).eval u ^ n i) =
      sourceMultiplier a b c d e w m j k x →
    ∃ (B : ℝ → ℝ) (A E R : ℝ) (J : ℝ → ℝ), UnsplitPoleChoice q r α β R J ∧
      let G (v : ℝ) := B v * Y v + unsplitResidual q r α β A E R J v
      HasDerivAt (fun v => chartPhase FieldInterpretation.real a b c d e v * G (reciprocalCoordinate d e v))
        (poweredSource PowerExtension.real a b c d e w m j k x) x := by
  intro u Y hF hW
  obtain ⟨B,A,E,R,h⟩ := real_unsplit_cubic_terminal hq hr hβ n N
  obtain ⟨J,hJ,h⟩ := h (inv_ne_zero hD.ne' : u ≠ 0) (hcurve u ▸ hF)
  let L := InterpretationLaws.real
  refine ⟨B,A,E,R,J,hJ,?_⟩
  let G (v : ℝ) := B v * Y v + unsplitResidual q r α β A E R J v
  refine close_reciprocal_residual L w m j k he hx
    (L.root_of_pos (u := linear d e (x^2)) hD).1 (L.root_of_pos (u := quadratic a b c (x^2)) hT).1
    (Or.inl hD) (Or.inl hT) hW G (L.root_of_pos (u := cubic a b c d e u) hF).1 ?_
  rw [hcurve u]
  exact h

end
end OSR.RubiExtension.QuarticQuotients.WrittenReciprocal
