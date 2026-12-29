module

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsAppellOnTheWrittenArgumentChart
public import OSR.Toolkit.ComplexRightHalfScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AppellF1Calc

@[expose] public section
noncomputable section

/-!
# Two complex binomials with right-half-plane scales

When the coordinate order is real and between zero and one half, the
normalized bases are in the open right half-plane for positive slope ratios.
Their powers then factor with any right-half-plane scale, not just positive
real scales. The two Appell arguments avoid their cuts throughout the source.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology WeightedMonomialAppell

/-- The written Appell formula with no winding in either scale split. -/
def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales : CalculusRule :=
  { rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart with
    id := "integration.rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales"
    legacyId := rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.legacyId
    offCutReal := []
    offCutComplex := []
    conditions := [rightHalfPlaneScale "a", rightHalfPlaneScale "c",
      .gt (.var "n") (.int 0), .gt (.int 1) (.app2 .mul (.int 2) (.var "n")),
      .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0)] ++
      [.or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0))] }

noncomputable def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales.heads : List HeadSemantics := rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads

/-- The same local derivative applies to the unmodified formula on the whole source. -/
theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales_holds_complex :
    rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  let H := AppellF1DerivativeLaws.complex (l := rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales.heads)
    (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads]) hE
  simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate, firstArgument, secondArgument, rightHalfPlaneScale, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, hn, hn', hb, hd, hB'⟩ := hcs
  have distance (z : ℂ) (hz : (FieldInterpretation.complex.withHeadInterpretation E).lt
      ((FieldInterpretation.complex.withHeadInterpretation E).fn .abs (z - 1))
      ((FieldInterpretation.complex.withHeadInterpretation E).fn .abs (z + 1))) :
      ‖z - 1‖ < ‖z + 1‖ := by exact hz.2.2
  change (0 : ℂ).im = 0 ∧ n.im = 0 ∧ 0 < n.re at hn
  have ha' : 0 < a.re := re_pos_of_norm_sub_lt_norm_add (distance a (by simpa [sub_eq_add_neg] using ha.2.2))
  have hc' : 0 < c.re := re_pos_of_norm_sub_lt_norm_add (distance c (by simpa [sub_eq_add_neg] using hc.2.2))
  have a0 : a ≠ 0 := fun h => by simp [h] at ha'
  have c0 : c ≠ 0 := fun h => by simp [h] at hc'
  have n0 : n ≠ 0 := fun h => by simpa [h] using hn.2.2
  have hn₂ : 2 * n.re < 1 := by simpa [Complex.mul_re] using hn'.2.2
  have hB : ¬IsNonpositiveInteger ((m + 1) * n⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => H.pos _ h.2
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  have hF1 := hF.1.1
  have hF3 := hF.1.2.1
  have p1 := hF1.self_of_nhds
  have p3 := hF3.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have e0 := left_ne_zero_of_mul u0
  have t0 := K.ne_zero _ _ p3
  have pos (B A v : ℂ) (hv : v ≠ 0) (hB : 0 < (B * A⁻¹).re) (hBi : (B * A⁻¹).im = 0) :
      0 < (1 + B * v ^ n * A⁻¹).re := by
    rw [show B * v ^ n * A⁻¹ = (B * A⁻¹) * v ^ n by ring]
    exact re_one_add_mul_cpow_pos hv hn.2.1 hn.2.2 hn₂ hB hBi
  have ho := hF3.mono fun v hv =>
    (show 1 - -(b * v ^ n * a⁻¹) ∈ Complex.slitPlane ∧ 1 - -(d * v ^ n * c⁻¹) ∈ Complex.slitPlane by
      rw [sub_neg_eq_add, sub_neg_eq_add]
      exact ⟨Complex.mem_slitPlane_iff.mpr (.inl (pos b a v (K.ne_zero _ _ hv) hb.2.2.2 hb.2.2.1)),
        Complex.mem_slitPlane_iff.mpr (.inl (pos d c v (K.ne_zero _ _ hv) hd.2.2.2 hd.2.2.1))⟩)
  have split (A B p : ℂ) (A0 : A ≠ 0) (hA : 0 < A.re) (hW : 0 < (1 + B * t ^ n * A⁻¹).re) :
      (PowerExtension.complexWithHeads E).powDefined A p ∧
        (A + B * t ^ n) ^ p = A ^ p * (1 - -(B * t ^ n * A⁻¹)) ^ p := by
    refine ⟨.inl (Complex.mem_slitPlane_iff.mpr (.inl hA)), ?_⟩
    rw [sub_neg_eq_add, ← complex_cpow_mul_of_re_pos hA hW, show A * (1 + B * t ^ n * A⁻¹) = A + B * t ^ n by field_simp]
  obtain ⟨D₁, E₁⟩ := split a b p a0 ha' (pos b a t t0 hb.2.2.2 hb.2.2.1)
  obtain ⟨D₂, E₂⟩ := split c d q c0 hc' (pos d c t t0 hd.2.2.2 hd.2.2.1)
  refine ⟨⟨⟨⟨⟨D₁, D₂⟩, hF1.mono fun _ h => K.defined_add_one h⟩, .inl ⟨e0, hm⟩⟩,
    ⟨.inl n0, ⟨hF3, .inl a0⟩, hF3, .inl c0⟩,
    ho.mono fun _ h => ⟨by ring, hB, .inl h.1, .inl h.2⟩⟩, ?_⟩
  obtain ⟨o₁, o₂⟩ := ho.self_of_nhds
  have eq_pow (v n : ℂ) : (PowerExtension.complexWithHeads E).pow v n = v ^ n := rfl
  have key : ∀ b a v : ℂ, -(b * v ^ n * a⁻¹) = -(b * a⁻¹) * v ^ n := fun b a v => by ring
  simp only [eq_pow, key] at o₁ o₂ E₁ E₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -p) (b₂ := -q) (w := fun v => v ^ n)
    (y := fun v => (PowerExtension.complexWithHeads E).pow (e * v) (m + 1)) (σ := n * t⁻¹ * (PowerExtension.complexWithHeads E).pow (e * t) (m + 1))
    hB (.inl o₁) (.inl o₂) ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (K.hasDerivAt_pow_div p3) (by simp only [eq_pow]; field_simp)).mul_const ((PowerExtension.complexWithHeads E).pow a p * (PowerExtension.complexWithHeads E).pow c q * ((m + 1)⁻¹ * e⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by simp only [eq_pow]; ring)
  rw [neg_neg, neg_neg, K.pow_add_one m u0, E₁, E₂]
  simp only [eq_pow]
  field_simp

/-- Both normalizing scales may equal `1+i` at fractional orders. -/
theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales_instance_complex :
    let env : String → ℂ := fun k =>
      if k = "a" ∨ k = "b" ∨ k = "c" ∨ k = "d" then 1 + Complex.I
      else if k = "n" then 1 / 4 else if k = "p" ∨ k = "q" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales.body := by
  have h0 : 1 + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hn : (1 : ℂ) / 4 ≠ 0 := by norm_num
  have hnorm : (1 : ℝ) < ‖(1 : ℂ) + Complex.I + 1‖ := by
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < (1 + Complex.I + 1).re) (Complex.re_le_norm _)
  norm_num [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormWithRightHalfPlaneScales, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate,
    rightHalfPlaneScale, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, intValue?_eq_some_iff, Function.update, h0, hn, hnorm, ← sub_eq_add_neg, Complex.cpow_neg_one,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, ← Complex.ofReal_natCast]

end OSR.Rubi
