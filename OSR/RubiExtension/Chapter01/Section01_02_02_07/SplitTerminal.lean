module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.CubicSheet
public import OSR.RubiExtension.Toolkit.RealSplitCubicIntegral
public import OSR.RubiExtension.Toolkit.ComplexSplitCubicIntegral

@[expose] public section

/-! # Split cubic terminals for the weighted quartic source

Use the split cubic reducer on the exact rational multiplier. The anchor
and the actual source sheet determine the local primitive; the complex
terminal keeps its written chart conditions.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Polynomial Filter Topology
open scoped BigOperators

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

def reciprocalCoordinate (d e x : K) : K := (linear d e (x ^ 2))⁻¹

def reciprocalSheet (I : FieldInterpretation K) (a b c d e x : K) : K :=
  reciprocalCoordinate d e x ^ 2 * sheet x (I.root (linear d e (x ^ 2)) 2)
    (I.root (quadratic a b c (x ^ 2)) 2)

def poweredSource (P : PowerExtension I) (a b c d e : K) (w : K → K) (m j k : ℤ) (x : K) : K :=
  x ^ (2 * m) * w (x ^ 2) * P.pow (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)) *
    P.pow (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : K))

def sourceMultiplier (a b c d e : K) (w : K → K) (m j k : ℤ) (x : K) : K :=
  -(weight m w (x ^ 2) * (linear d e (x ^ 2)) ^ j * (quadratic a b c (x ^ 2)) ^ k) / (2 * e)

omit [CharZero K] in
private theorem local_sheet (L : InterpretationLaws I P) {a b c d e x : K}
    (he : e ≠ 0) (hx : x ≠ 0) (hD : I.rootDefined (linear d e (x ^ 2)) 2)
    (hT : I.rootDefined (quadratic a b c (x ^ 2)) 2) (hD0 : linear d e (x ^ 2) ≠ 0)
    (hT0 : quadratic a b c (x ^ 2) ≠ 0) :
    let u := reciprocalCoordinate d e x
    let σ := reciprocalSheet I a b c d e x
    σ ≠ 0 ∧ σ ^ 2 = cubic a b c d e u := by
  refine ⟨?_, square_reciprocal_sheet he hD0 (L.root_sq _ hD) (L.root_sq _ hT)⟩
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hD0))
    (mul_ne_zero (mul_ne_zero hx (L.root_ne_zero hD hD0)) (L.root_ne_zero hT hT0))

theorem from_reciprocal_terminal (L : InterpretationLaws I P) {F : K → K}
    {a b c d e x : K} (w : K → K) (m j k : ℤ) (he : e ≠ 0) (hx : x ≠ 0)
    (hD : I.rootDefined (linear d e (x ^ 2)) 2) (hT : I.rootDefined (quadratic a b c (x ^ 2)) 2)
    (hDp : P.powDefined (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)))
    (hTp : P.powDefined (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : K)))
    (hF : HasDerivAt F (sourceMultiplier a b c d e w m j k x / reciprocalSheet I a b c d e x)
      (reciprocalCoordinate d e x)) :
    HasDerivAt (fun v => F (reciprocalCoordinate d e v)) (poweredSource P a b c d e w m j k x) x := by
  exact elliptic_terminal_pullback L w m j k he hx hD hT hDp hTp
    (by simpa only [sourceMultiplier, div_div, reciprocalSheet, reciprocalCoordinate] using hF)

omit [CharZero K] in
private theorem cubic_derivative {r s t q u : K} :
    HasDerivAt (fun v => q*((v-r)*(v-s)*(v-t)))
      (q*((u-s)*(u-t)+(u-r)*(u-t)+(u-r)*(u-s))) u := by
  have h (z : K) : HasDerivAt (fun v : K => v-z) 1 u := (hasDerivAt_id u).sub_const z
  refine (((h r).fun_mul (h s)).fun_mul (h t)).const_mul q |>.congr_deriv ?_
  ring

/-- Real split terminal off the original center. The rational presentation
and ordered cubic roots are computed before picking a local elliptic chart. -/
theorem real_split_reciprocal_terminal {ι : Type} {poles : Finset ι} {ρ : ι → ℝ}
    {a b c d e x r s t q : ℝ} (w : ℝ → ℝ) (m j k : ℤ) (he : e ≠ 0) (hx : x ≠ 0)
    (hD : 0 < linear d e (x ^ 2)) (hT : 0 < quadratic a b c (x ^ 2))
    (hrs : r < s) (hst : s < t) (hq : q ≠ 0)
    (hcurve : ∀ v, cubic a b c d e v = q*((v-r)*(v-s)*(v-t)))
    (hρ : Set.Pairwise ↑poles fun i l => ρ i ≠ ρ l)
    (hregular : ∀ i ∈ poles, reciprocalCoordinate d e x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial ℝ)
    (hweight : let u := reciprocalCoordinate d e x
      N.eval u / ∏ i ∈ poles, (u-ρ i)^n i = sourceMultiplier a b c d e w m j k x) :
    let u := reciprocalCoordinate d e x
    let Y := basedSheet FieldInterpretation.real (fun v => q*((v-r)*(v-s)*(v-t))) u
      (reciprocalSheet FieldInterpretation.real a b c d e x)
    ∃ (D : ℝ → ℝ) (A B : ℝ) (C : ι → ℝ),
      let ordinary := poles.filter fun i => ρ i ≠ r ∧ ρ i ≠ s ∧ ρ i ≠ t
      HasDerivAt (fun v => D (reciprocalCoordinate d e v) * Y (reciprocalCoordinate d e v) +
        realSplitCubicPrimitive ordinary ρ C r s t q u (Y u) A B (reciprocalCoordinate d e v))
        (poweredSource PowerExtension.real a b c d e w m j k x) x := by
  let L := InterpretationLaws.real
  have hd := (L.root_of_pos (u := linear d e (x ^ 2)) hD).1
  have ht := (L.root_of_pos (u := quadratic a b c (x ^ 2)) hT).1
  obtain ⟨hσ, hs⟩ := local_sheet L he hx hd ht hD.ne' hT.ne'
  dsimp only at hs hσ hweight ⊢
  rw [hcurve] at hs
  let u := reciprocalCoordinate d e x
  let Y := basedSheet FieldInterpretation.real (fun v => q*((v-r)*(v-s)*(v-t))) u
    (reciprocalSheet FieldInterpretation.real a b c d e x)
  have hF0 : q*((u-r)*(u-s)*(u-t)) ≠ 0 := hs ▸ pow_ne_zero 2 hσ
  have hY0 : Y u = reciprocalSheet FieldInterpretation.real a b c d e x :=
    basedSheet_at hF0 real_root_one_chart.2
  have hY := (basedSheet_germ L (cubic_derivative (u := u)) hσ hs
    real_root_one_chart.1 real_root_one_chart.2).1
  have hy : HasDerivAt Y (q*((u-s)*(u-t)+(u-r)*(u-t)+(u-r)*(u-s))/(2*Y u)) u := by
    simpa only [hY0] using hY
  obtain ⟨D,A,B,C,h⟩ := real_split_cubic_hermite_primitive_uniform hrs hst hq hρ n N
  have hS : Y u ^ 2 = q*((u-r)*(u-s)*(u-t)) := by rw [hY0, hs]
  obtain ⟨_, h⟩ := h (show Y u ≠ 0 by rw [hY0]; exact hσ) hS hy hregular
  have hEq : (N.eval u / ∏ i ∈ poles, (u-ρ i)^n i) / Y u =
      sourceMultiplier a b c d e w m j k x / reciprocalSheet FieldInterpretation.real a b c d e x := by
    rw [hY0, hweight]
  dsimp only at h
  rw [hEq] at h
  exact ⟨D,A,B,C,from_reciprocal_terminal L w m j k he hx hd ht (Or.inl hD) (Or.inl hT) h⟩

/-- Complex split terminal on the openly guarded affine Legendre chart. -/
theorem complex_split_reciprocal_terminal {ι : Type} {poles : Finset ι} {ρ : ι → ℂ}
    {a b c d e x r s t q : ℂ} (w : ℂ → ℂ) (m j k : ℤ) (he : e ≠ 0) (hx : x ≠ 0)
    (hD : FieldInterpretation.complex.rootDefined (linear d e (x ^ 2)) 2)
    (hT : FieldInterpretation.complex.rootDefined (quadratic a b c (x ^ 2)) 2)
    (hDp : PowerExtension.complex.powDefined (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : ℂ)))
    (hTp : PowerExtension.complex.powDefined (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : ℂ)))
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (hq : q ≠ 0)
    (hcurve : ∀ v, cubic a b c d e v = q*((v-r)*(v-s)*(v-t)))
    (hρ : Set.InjOn ρ ↑poles) (hregular : ∀ i ∈ poles, reciprocalCoordinate d e x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial ℂ)
    (hweight : let u := reciprocalCoordinate d e x
      N.eval u / ∏ i ∈ poles, (u-ρ i)^n i = sourceMultiplier a b c d e w m j k x) :
    let u := reciprocalCoordinate d e x
    let U := cubicLegendreCoordinate r s
    let k₀ := (s-r)/(t-r)
    let τ := fun i => U (ρ i)
    let Y := basedSheet FieldInterpretation.complex (fun v => q*((v-r)*(v-s)*(v-t))) u
      (reciprocalSheet FieldInterpretation.complex a b c d e x)
    U u ≠ 0 → 1-U u ∈ Complex.slitPlane → 1-k₀*U u ∈ Complex.slitPlane →
    (∀ i ∈ poles, τ i*(1-τ i)*(1-k₀*τ i) ≠ 0 → 1-(τ i)⁻¹*U u ∈ Complex.slitPlane) →
    ∃ (B : ℂ → ℂ) (A E : ℂ) (R : ι → ℂ),
      HasDerivAt (fun v => complexSplitCubicPrimitive poles ρ R r s t q u Y B A E
        (reciprocalCoordinate d e v)) (poweredSource PowerExtension.complex a b c d e w m j k x) x := by
  try dsimp only at hweight ⊢
  intro hU h1 hk hPi
  let L := InterpretationLaws.complex
  obtain ⟨hσ, hs⟩ := local_sheet L he hx hD hT (L.pow.ne_zero _ _ hDp) (L.pow.ne_zero _ _ hTp)
  try dsimp only at hs hσ
  rw [hcurve] at hs
  let u := reciprocalCoordinate d e x
  let Y := basedSheet FieldInterpretation.complex (fun v => q*((v-r)*(v-s)*(v-t))) u
    (reciprocalSheet FieldInterpretation.complex a b c d e x)
  have hF0 : q*((u-r)*(u-s)*(u-t)) ≠ 0 := hs ▸ pow_ne_zero 2 hσ
  have hY0 : Y u = reciprocalSheet FieldInterpretation.complex a b c d e x :=
    basedSheet_at hF0 complex_root_one_chart.2
  obtain ⟨hy,hySq⟩ := basedSheet_germ L (cubic_derivative (u := u)) hσ hs
    complex_root_one_chart.1 complex_root_one_chart.2
  obtain ⟨B,A,E,R,_,h⟩ := complex_split_cubic_hermite_primitive hrs hrt hst hq
    hy.differentiableAt hySq hρ hregular n N hU h1 hk hPi
  change HasDerivAt (complexSplitCubicPrimitive poles ρ R r s t q u Y B A E)
    ((N.eval u / ∏ i ∈ poles, (u-ρ i)^n i) / Y u) u at h
  rw [hweight, hY0] at h
  exact ⟨B,A,E,R,from_reciprocal_terminal L w m j k he hx hD hT hDp hTp h⟩

end
end OSR.RubiExtension.QuarticQuotients
