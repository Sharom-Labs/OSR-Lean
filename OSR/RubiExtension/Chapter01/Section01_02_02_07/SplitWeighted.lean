module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitFraction
import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitNormalization

@[expose] public section

/-! # Weighted split cubic, with the exact normalized denominator -/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Polynomial

noncomputable section

/-- On the regular complex chart the only prospective third-kind pole
is old infinity. The numerator and orders are constructed from the finite
weight and the original integer shifts, not assumed as extra inputs. -/
theorem complex_split_weighted_terminal {ν : ℕ} (p : Fin (ν+1) → ℂ) (m j k : ℤ)
    {c d e A B x : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) (hDA : d+e*A ≠ 0) (hDB : d+e*B ≠ 0)
    (hD : FieldInterpretation.complex.rootDefined (linear d e (x^2)) 2)
    (hT : FieldInterpretation.complex.rootDefined (quadratic (c*A*B) (-c*(A+B)) c (x^2)) 2)
    (hDp : PowerExtension.complex.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : ℂ)))
    (hTp : PowerExtension.complex.powDefined (quadratic (c*A*B) (-c*(A+B)) c (x^2)) (2⁻¹ + ((k-1 : ℤ) : ℂ))) :
    let r := 1/d
    let s := 1/(d+e*A)
    let t := 1/(d+e*B)
    let q := (-d)*(c*(d+e*A)*(d+e*B))/e^3
    let u := reciprocalCoordinate d e x
    let U := cubicLegendreCoordinate r s
    let k₀ := (s-r)/(t-r)
    let Y := basedSheet FieldInterpretation.complex (fun v => q*((v-r)*(v-s)*(v-t))) u
      (reciprocalSheet FieldInterpretation.complex (c*A*B) (-c*(A+B)) c d e x)
    let ρ := splitPoles r s t
    U u ≠ 0 → 1-U u ∈ Complex.slitPlane → 1-k₀*U u ∈ Complex.slitPlane →
    1-(U 0)⁻¹*U u ∈ Complex.slitPlane →
    ∃ (S : ℂ → ℂ) (F E : ℂ) (R : Fin 4 → ℂ),
      HasDerivAt (fun v => complexSplitCubicPrimitive Finset.univ ρ R r s t q u Y S F E
        (reciprocalCoordinate d e v))
      (poweredSource PowerExtension.complex (c*A*B) (-c*(A+B)) c d e
        (coefficientsPolynomial p).eval m j k x) x := by
  intro r s t q u U k₀ Y ρ hU h1 hk h0
  obtain ⟨hq,hinj,hL,hQ,hcurve⟩ := reciprocal_split_normalization hc hd he hA hB hAB hDA hDB
  have hrs : r ≠ s := fun h => (by decide : (0 : Fin 4) ≠ 1) (hinj h)
  have hrt : r ≠ t := fun h => (by decide : (0 : Fin 4) ≠ 2) (hinj h)
  have hst : s ≠ t := fun h => (by decide : (1 : Fin 4) ≠ 2) (hinj h)
  let L := InterpretationLaws.complex
  have hD₀ := L.pow.ne_zero _ _ hDp
  have hu : u ≠ 0 := inv_ne_zero hD₀
  have hsq := square_reciprocal_sheet he hD₀ (L.root_sq _ hD) (L.root_sq _ hT)
  change reciprocalSheet FieldInterpretation.complex (c*A*B) (-c*(A+B)) c d e x ^ 2 =
    cubic (c*A*B) (-c*(A+B)) c d e u at hsq

  have hσ : reciprocalSheet FieldInterpretation.complex (c*A*B) (-c*(A+B)) c d e x ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hu) (mul_ne_zero (mul_ne_zero hx (L.root_ne_zero hD hD₀)) (L.root_ne_zero hT (L.pow.ne_zero _ _ hTp)))
  have hval : q*((u-r)*(u-s)*(u-t)) ≠ 0 := by
    rw [← hcurve u, ← hsq]
    exact pow_ne_zero 2 hσ
  have hregular (i : Fin 4) (_hi : i ∈ (Finset.univ : Finset (Fin 4))) : u ≠ ρ i := by
    fin_cases i
    · intro hh; exact hval (by change u = r at hh; rw [hh]; simp)
    · intro hh; exact hval (by change u = s at hh; rw [hh]; simp)
    · intro hh; exact hval (by change u = t at hh; rw [hh]; simp)
    · exact hu
  have hweight := split_weight_fraction p m j k he hD₀ hL hQ
  refine complex_split_reciprocal_terminal (coefficientsPolynomial p).eval m j k he hx hD hT hDp hTp
    hrs hrt hst hq hcurve hinj.injOn hregular _ _ hweight hU h1 hk ?_
  intro i _ hi
  fin_cases i
  · exfalso
    apply hi
    change U r * _ * _ = 0
    simp [U, cubicLegendreCoordinate]
  · exfalso
    apply hi
    change U s * (1-U s) * _ = 0
    rw [show U s = 1 by exact div_self (sub_ne_zero.2 hrs.symm)]
    simp
  · exfalso
    apply hi
    change U t * _ * (1-k₀*U t) = 0
    have ht : k₀*U t = 1 := by
      dsimp [k₀,U,cubicLegendreCoordinate]
      field_simp [sub_ne_zero.2 hrs.symm, sub_ne_zero.2 hrt.symm]
    rw [ht]
    simp
  · exact h0

private theorem order_split_roots {r s t : ℝ} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∃ R S T : ℝ, R < S ∧ S < T ∧ ∀ v, (v-r)*(v-s)*(v-t) = (v-R)*(v-S)*(v-T) := by
  rcases lt_or_gt_of_ne hrs with h | h <;> rcases lt_or_gt_of_ne hrt with h' | h' <;>
    rcases lt_or_gt_of_ne hst with h'' | h''
  · exact ⟨r,s,t,h,h'',fun _ => rfl⟩
  · exact ⟨r,t,s,h',h'',fun _ => by ring⟩
  · exact ((h.trans h'').not_gt h').elim
  · exact ⟨t,r,s,h',h,fun _ => by ring⟩
  · exact ⟨s,r,t,h,h',fun _ => by ring⟩
  · exact ((h.trans h').not_gt h'').elim
  · exact ⟨s,t,r,h'',h',fun _ => by ring⟩
  · exact ⟨t,s,r,h'',h,fun _ => by ring⟩

/-- Every regular real point of a split reciprocal cubic is handled by the
ordered real terminal, while the rational weight keeps its own pole order. -/
theorem real_split_weighted_terminal {ν : ℕ} (p : Fin (ν+1) → ℝ) (m j k : ℤ)
    {c d e A B x : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) (hDA : d+e*A ≠ 0) (hDB : d+e*B ≠ 0)
    (hD : 0 < linear d e (x^2)) (hT : 0 < quadratic (c*A*B) (-c*(A+B)) c (x^2)) :
    let q := (-d)*(c*(d+e*A)*(d+e*B))/e^3
    let u := reciprocalCoordinate d e x
    let ρ := splitPoles (1/d) (1/(d+e*A)) (1/(d+e*B))
    ∃ r s t : ℝ, r < s ∧ s < t ∧
      (∀ v, cubic (c*A*B) (-c*(A+B)) c d e v = q*((v-r)*(v-s)*(v-t))) ∧
      let Y := basedSheet FieldInterpretation.real (fun v => q*((v-r)*(v-s)*(v-t))) u
        (reciprocalSheet FieldInterpretation.real (c*A*B) (-c*(A+B)) c d e x)
      let ordinary := (Finset.univ : Finset (Fin 4)).filter fun i => ρ i ≠ r ∧ ρ i ≠ s ∧ ρ i ≠ t
      ∃ (S : ℝ → ℝ) (F E : ℝ) (R : Fin 4 → ℝ),
        HasDerivAt (fun v => S (reciprocalCoordinate d e v) * Y (reciprocalCoordinate d e v) +
          realSplitCubicPrimitive ordinary ρ R r s t q u (Y u) F E (reciprocalCoordinate d e v))
          (poweredSource PowerExtension.real (c*A*B) (-c*(A+B)) c d e
            (coefficientsPolynomial p).eval m j k x) x := by
  intro q u ρ
  obtain ⟨hq,hinj,hL,hQ,hcurve⟩ := reciprocal_split_normalization hc hd he hA hB hAB hDA hDB
  have hrs : ρ 0 ≠ ρ 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hinj h)
  have hrt : ρ 0 ≠ ρ 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (hinj h)
  have hst : ρ 1 ≠ ρ 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (hinj h)
  obtain ⟨r,s,t,hrs',hst',hperm⟩ := order_split_roots hrs hrt hst
  have hcubic (v : ℝ) : cubic (c*A*B) (-c*(A+B)) c d e v = q*((v-r)*(v-s)*(v-t)) := by
    rw [hcurve]
    exact congrArg (q*·) (hperm v)
  have hu : u ≠ 0 := inv_ne_zero hD.ne'
  let L := InterpretationLaws.real
  have hd' := (L.root_of_pos (u := linear d e (x^2)) hD).1
  have ht' := (L.root_of_pos (u := quadratic (c*A*B) (-c*(A+B)) c (x^2)) hT).1
  have hσ : reciprocalSheet FieldInterpretation.real (c*A*B) (-c*(A+B)) c d e x ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hu) (mul_ne_zero (mul_ne_zero hx (L.root_ne_zero hd' hD.ne')) (L.root_ne_zero ht' hT.ne'))
  have hsq := square_reciprocal_sheet he hD.ne' (L.root_sq _ hd') (L.root_sq _ ht')
  change reciprocalSheet FieldInterpretation.real (c*A*B) (-c*(A+B)) c d e x ^ 2 =
    cubic (c*A*B) (-c*(A+B)) c d e u at hsq
  have hval : q*((u-ρ 0)*(u-ρ 1)*(u-ρ 2)) ≠ 0 := by
    change q*((u-1/d)*(u-1/(d+e*A))*(u-1/(d+e*B))) ≠ 0
    rw [← hcurve u, ← hsq]
    exact pow_ne_zero 2 hσ
  have hregular (i : Fin 4) (_hi : i ∈ (Finset.univ : Finset (Fin 4))) : u ≠ ρ i := by
    fin_cases i
    · intro hh; exact hval (by change u = ρ 0 at hh; rw [hh]; simp)
    · intro hh; exact hval (by change u = ρ 1 at hh; rw [hh]; simp)
    · intro hh; exact hval (by change u = ρ 2 at hh; rw [hh]; simp)
    · exact hu
  refine ⟨r,s,t,hrs',hst',hcubic,?_⟩
  exact real_split_reciprocal_terminal (coefficientsPolynomial p).eval m j k he hx hD hT
    hrs' hst' hq hcubic (fun _ _ _ _ h heq => h (hinj heq)) hregular _ _
    (split_weight_fraction p m j k he hD.ne' hL hQ)

end
end OSR.RubiExtension.QuarticQuotients
