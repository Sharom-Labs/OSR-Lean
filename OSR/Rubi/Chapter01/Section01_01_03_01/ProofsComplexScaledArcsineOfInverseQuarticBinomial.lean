module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules023To026AndVersion4_16Rule022
public import OSR.Toolkit.EllipticScaledArcsine
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules025To026OfSqrtQuarticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! Complex scaled arcsine forms for exterior quartic binomials. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  have h := (PowerDerivativeLaws.complexWithHeads E).pow_int u 4
  push_cast at h
  exact h.trans (by norm_cast)

private theorem both_axes_cut_iff {z : ℂ} :
    z ∈ Complex.slitPlane ∧ -z ∈ Complex.slitPlane ↔ z.im ≠ 0 := by
  rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
  constructor
  · intro h hi
    linarith [h.1.resolve_right (not_not_intro hi), h.2.resolve_right (not_not_intro hi)]
  · exact fun h => ⟨Or.inr h, Or.inr h⟩

/-- Keep the printed ratio form off both axes, exactly where its roots and amplitude are valid. -/
def rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm with
    id := rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := scaledArcsineAxisCuts "x" }

def rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.heads

theorem rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => branchCutsAreThin_scaledArcsineAxisCuts (E := E))
    fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two, complex_pow4] at hc hF ⊢
  simp [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineAxisCuts, evalWithPowers, K.pow_two,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hC
  generalize env "a" = a, env "b" = b at *
  have ha : a.re < 0 := hc.1.2.2
  have hb : 0 < b.re := hc.2.2.2
  have haim : a.im = 0 := hc.1.1
  have hbim : b.im = 0 := hc.2.2.1
  have hae : a = (a.re : ℂ) := Complex.ext rfl (by simpa using haim)
  have hbe : b = (b.re : ℂ) := Complex.ext rfl (by simpa using hbim)
  generalize ha' : a.re = aR at *
  generalize hb' : b.re = bR at *
  subst a
  subst b
  have hDpos : 0 < -(aR * bR) := neg_pos.2 (mul_neg_of_neg_of_pos ha hb)
  have hD := Real.sqrt_pos.2 hDpos
  have hDsq := Real.sq_sqrt hDpos.le
  have rootD : (FieldInterpretation.complex.withHeadInterpretation E).root (-((aR : ℂ) * bR)) 2 =
      (√(-(aR * bR)) : ℝ) := by
    change ComplexFunctions.sqrt (-((aR : ℂ) * bR)) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, complex_sqrt_ofReal hDpos.le]
  have rootDefD : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (-((aR : ℂ) * bR)) 2 := by
    refine ⟨intValue?_two_complex, Or.inl ?_⟩
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane]
    exact hDpos
  rw [rootD]
  generalize hd' : √(-(aR * bR)) = D at *
  let α := aR / (2 * D)
  let P := fun x : ℂ => (α : ℂ) + 2⁻¹ * x ^ 2
  let A := fun x : ℂ => (aR : ℂ) + bR * x ^ 4
  have dc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ac : (aR : ℂ) ≠ 0 := by exact_mod_cast ha.ne
  have αn : α < 0 := div_neg_of_neg_of_pos ha (by positivity)
  have α0 : (α : ℂ) ≠ 0 := by exact_mod_cast αn.ne
  have k0 : (4 : ℂ) * (D : ℂ) ^ 2 / aR ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 dc)) ac
  have fac (x : ℂ) : A x = (4 * (D : ℂ) ^ 2 / aR) * P x * (P x - x ^ 2) := by
    have hs : (D : ℂ) ^ 2 = -((aR : ℂ) * bR) := by exact_mod_cast hDsq
    dsimp only [A, P, α]
    push_cast
    field_simp [dc, ac]
    linear_combination 4 * x ^ 4 * hs
  have pform (x : ℂ) : (aR + (D : ℂ) * x ^ 2) * ((D : ℂ)⁻¹ * 2⁻¹) = P x := by
    dsimp only [P, α]
    push_cast
    field_simp [dc]
  have near := (hC.1.and hC.2).mono fun x h => both_axes_cut_iff.mp h
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have cuts (x : ℂ) (hx : (x ^ 2).im ≠ 0) : P x ∈ Complex.slitPlane ∧
      (P x - x ^ 2) / P x ∈ Complex.slitPlane ∧ (α : ℂ) / P x ∈ Complex.slitPlane := by
    have hp := (scaled_arcsine_exterior_cuts (b := 2⁻¹) αn (by norm_num) (x := x)).2 hx
    have hu := scaled_arcsine_exterior_arc (b := 2⁻¹) αn.ne (by norm_num) hx
    push_cast at hp hu
    exact ⟨hp.1, hu, hp.2⟩
  let U := fun x : ℂ => (P x - x ^ 2) / P x
  let V := fun x : ℂ => (α : ℂ) / P x
  have aux (x : ℂ) : (aR + (D : ℂ) * x ^ 2) = 2 * D * P x := by
    dsimp only [P, α]
    push_cast
    field_simp [dc]
  have up (x : ℂ) : (aR + -((D : ℂ) * x ^ 2)) * (aR + (D : ℂ) * x ^ 2)⁻¹ = U x := by
    rw [aux]; dsimp only [U]; rw [div_eq_mul_inv, mul_inv]
    have eq : (aR : ℂ) + -((D : ℂ) * x ^ 2) = 2 * D * (P x - x ^ 2) := by
      dsimp only [P, α]
      push_cast
      field_simp [dc]
      ring
    rw [eq]
    field_simp [dc]
  have vp (x : ℂ) : (aR : ℂ) * (aR + (D : ℂ) * x ^ 2)⁻¹ = V x := by
    rw [aux, mul_inv]; dsimp only [V]; rw [div_eq_mul_inv]
    push_cast [α]
    rw [div_eq_mul_inv]
    ring
  have dp (x : ℂ) : (aR + (D : ℂ) * x ^ 2) * (D : ℂ)⁻¹ = 2 * P x := by
    rw [aux]
    field_simp [dc]
  have q2 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 2 := by
    change _ ∧ _ ∧ (0 : ℝ) < (2 : ℂ).re
    norm_num
  have s2 := R.pos _ q2
  have ds : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (2 * P x) 2 ∧
      (FieldInterpretation.complex.withHeadInterpretation E).root (2 * P x) 2 =
        (FieldInterpretation.complex.withHeadInterpretation E).root 2 2 *
          (FieldInterpretation.complex.withHeadInterpretation E).root (P x) 2 := by
    filter_upwards [near] with x hx
    have hIm : (P x).im ≠ 0 := by simpa [P, Complex.add_im, Complex.mul_im, Complex.inv_re, Complex.inv_im] using hx
    have hh : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (2 * P x) 2 :=
      ⟨intValue?_two_complex, Or.inl (Complex.mem_slitPlane_iff.2 (Or.inr (by
        simpa [Complex.mul_im] using (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hIm))))⟩
    exact ⟨hh, (R.mul 2 (P x) q2 hh).2⟩
  simp only [up, vp, dp, pform]
  have bds x (hx : (x ^ 2).im ≠ 0) :=
    let h := cuts x hx
    hasDerivAt_elliptic_scaled_arcsine h.1 h.2.1 h.2.2
  have h₁ := (bds t near.self_of_nhds).1
  have h₂ := (bds t near.self_of_nhds).2.1
  have rd {z : ℂ} (hz : z ∈ Complex.slitPlane) : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined z 2 :=
    ⟨intValue?_two_complex, Or.inl hz⟩
  have invAux : ∀ᶠ x in 𝓝 t, (aR : ℂ) + (D : ℂ) * x ^ 2 ≠ 0 := near.mono fun x hx => by
    rw [aux]
    exact mul_ne_zero (mul_ne_zero (by norm_num) dc) (Complex.slitPlane_ne_zero (cuts x hx).1)
  refine ⟨?_, ?_⟩
  · have dAux : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (-((aR : ℂ) * bR)) 2 ∧
        ∀ᶠ x in 𝓝 t, (aR : ℂ) + (D : ℂ) * x ^ 2 ≠ 0 ∨
          (PowerExtension.complexWithHeads E).powDefined ((aR : ℂ) + (D : ℂ) * x ^ 2) (-1) :=
      ⟨rootDefD, invAux.mono fun _ h => Or.inl h⟩
    refine ⟨⟨⟨⟨dAux, near.mono fun x hx => rd (cuts x hx).2.1⟩,
      ⟨rootDefD, Or.inl dc⟩, ds.mono fun _ h => h.1⟩,
      ⟨⟨⟨s2.1, hF.1⟩, dAux, near.mono fun x hx => rd (cuts x hx).2.2⟩, ?_⟩⟩,
      ⟨⟨⟨⟨rootDefD, Or.inl dc⟩, near.mono fun x hx => rd (cuts x hx).1⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (hA.and near).mono fun x h =>
        Or.inl ⟨⟨R.root_ne_zero s2.1 s2.2, sqrt_ne_zero_of_mem_slitPlane h.1⟩, sqrt_ne_zero_of_mem_slitPlane (cuts x h.2).2.2⟩
    · exact near.mono fun x hx => Or.inl (sqrt_ne_zero_of_mem_slitPlane (cuts x hx).1)
    · refine h₁.mono fun x hx => ?_
      change (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (x * (ComplexFunctions.sqrt (P x))⁻¹)
      simpa only [div_eq_mul_inv] using hx
    · refine h₂.mono fun x hx => ?_
      change ComplexEllipticFDomain (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) (2 : ℂ)⁻¹
      simpa only [div_eq_mul_inv] using hx
  · obtain ⟨hp, hu, hv⟩ := cuts t near.self_of_nhds
    have dd := (hasDerivAt_elliptic_scaled_arcsine_ratio α0 k0 hp hu hv ((fac t) ▸ hA.self_of_nhds)).1
    let L := fun x : ℂ => (4 * (D : ℂ) ^ 2 / aR) * P x * (P x - x ^ 2)
    change HasDerivAt (fun x => ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (U x) /
      (ComplexFunctions.sqrt (L x) * ComplexFunctions.sqrt (V x)) *
        Heads.complexEllipticF (ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))) (2 : ℂ)⁻¹)
      (ComplexFunctions.sqrt (L t))⁻¹ t at dd
    rw [show L = A from funext fun x => (fac x).symm] at dd
    refine dd.congr_of_eventuallyEq ?_
    filter_upwards [ds] with x hx
    rw [hx.2]
    change ComplexFunctions.sqrt (U x) * (ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (P x)) *
        ((ComplexFunctions.sqrt (V x))⁻¹ * ((ComplexFunctions.sqrt (A x))⁻¹ * (ComplexFunctions.sqrt 2)⁻¹)) *
        Heads.complexEllipticF (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) (2 : ℂ)⁻¹ = _
    simp only [div_eq_mul_inv, mul_inv]
    have ht2 : ComplexFunctions.sqrt 2 ≠ 0 := R.root_ne_zero s2.1 s2.2
    field_simp [ht2]

private def scaledArcsineSample (s : String) : ℂ := if s = "a" then -1 else 1

private theorem scaled_arcsine_sample_near {t : ℂ} (ht : -1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, -1 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => -1 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)

theorem rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts env (2 + Complex.I) := by
  have hs : ((-1 + (2 + Complex.I) ^ 4 : ℂ)).im ≠ 0 := by
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  refine ⟨scaledArcsineSample, ?_, ?_⟩
  · norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, Condition.Holds,
      Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · filter_upwards [scaled_arcsine_sample_near (Complex.mem_slitPlane_iff.2 (Or.inr hs))] with x hx
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, Defined, eval,
      FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex,
      show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx, sqrt_ne_zero_of_mem_slitPlane hx]

/-- With `a = -1`, `b = 1`, `x = 2i`, the quartic is 15 but the amplitude root has radicand `-5/2`. -/
theorem rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P scaledArcsineSample c := by
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update scaledArcsineSample "x" x) rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [scaled_arcsine_sample_near ht] with x hx
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_neg_one_complex, intValue?_two_complex, complex_pow4,
      hx, sqrt_ne_zero_of_mem_slitPlane hx]
  have bad := (h.2 E hE scaledArcsineSample hc t hF).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, complex_sqrt_one, h2, h4] at bad
  have hn := bad.2.1.1.1
  norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hn

theorem rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P scaledArcsineSample c := by
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update scaledArcsineSample "x" x) rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [scaled_arcsine_sample_near ht] with x hx
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_neg_one_complex, intValue?_two_complex, complex_pow4,
      hx, sqrt_ne_zero_of_mem_slitPlane hx]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE scaledArcsineSample (by constants_off_cuts [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample]) hc t hF).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, complex_sqrt_one, h2, h4] at bad
  have hn := bad.2.1.1.1
  norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hn

/-- Use the principal-root ratio form, retaining the integer condition on the coefficient. -/
def rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm with
    id := rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    result := rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.result
    offCutComplex := scaledArcsineAxisCuts "x" }

def rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.heads

theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => ⟨branchCutsAreThin_scaledArcsineAxisCuts, ?_⟩⟩
  intro env hc t hF
  have hsub : ∀ c ∈ rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    intro c hm
    apply hc c
    simp [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm] at hm
    rcases hm with rfl | rfl <;> simp [CalculusRule.awayFromBranchCuts, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm]
  exact rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex.2 E hE |>.2 env hsub t hF

theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts env (2 + Complex.I) := by
  have hs : ((-1 + (2 + Complex.I) ^ 4 : ℂ)).im ≠ 0 := by
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  refine ⟨scaledArcsineSample, ?_, ?_⟩
  · norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, Condition.Holds,
      Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, complex_sqrt_one,
      show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  · filter_upwards [scaled_arcsine_sample_near (Complex.mem_slitPlane_iff.2 (Or.inr hs))] with x hx
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, Defined, eval,
      FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex,
      show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx, sqrt_ne_zero_of_mem_slitPlane hx]

/-- With `a = -1`, `b = 1`, `x = 2i`, the quartic is 15 but the amplitude root has radicand `-5/2`. -/
theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P scaledArcsineSample c := by
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, complex_sqrt_one, intValue?_two_complex,
      show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update scaledArcsineSample "x" x) rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [scaled_arcsine_sample_near ht] with x hx
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_neg_one_complex, intValue?_two_complex, complex_pow4,
      hx, sqrt_ne_zero_of_mem_slitPlane hx]
  have bad := (h.2 E hE scaledArcsineSample hc t hF).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, complex_sqrt_one, h2, h4] at bad
  norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply] at bad

theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P scaledArcsineSample c := by
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, complex_sqrt_one, intValue?_two_complex,
      show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update scaledArcsineSample "x" x) rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [scaled_arcsine_sample_near ht] with x hx
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, I, P, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_neg_one_complex, intValue?_two_complex, complex_pow4,
      hx, sqrt_ne_zero_of_mem_slitPlane hx]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE scaledArcsineSample (by constants_off_cuts [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample]) hc t hF).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, scaledArcsineSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, complex_sqrt_one, h2, h4] at bad
  norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply] at bad

end OSR.Rubi
