module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.EllipticSingleArctanQuartic
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsExteriorArcsineOfInverseQuartic -- shake: keep (proof discovery)
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticLinearArcsineQuartic
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! The linear-arcsine inverse quartic off the cuts of its two normalized factors. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed form where both normalized quartic factors avoid their cuts. -/
def rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [quarticArctanCut false, quarticArctanCut true] }

def rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  simpa using PowerDerivativeLaws.pow_int (PowerDerivativeLaws.complexWithHeads E) u (4 : ℤ)

theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => ?_) fun E hE env hc t hF hC => ?_
  · apply branchCutsAreThin_of_linear_arcsine_quartic
    intro env h
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, K.pow_two] at h
    exact ⟨h.2.1, h.2.2.2.1, h.1⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two, complex_pow4] at hc hF hC ⊢
  simp [quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
    evalWithPowers, K.pow_neg_one, K.pow_two] at hC
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hΔ, ha, _, hc0, hpos⟩ := hc
  obtain ⟨hD, hΔ0⟩ := R.pos _ hΔ
  have hs2 := R.sq _ hD
  have hs0 := R.root_ne_zero hD hΔ0
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = s at *
  have hp : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (-((b + s) * a⁻¹)) := by
    obtain ⟨hi, -, hre⟩ := hpos.2
    exact ⟨by simp, by rw [Complex.neg_im, hi, neg_zero], by simpa using hre⟩
  obtain ⟨hQ, hq0, hr0, hbs, hq2, hb, hcf, hm⟩ :=
    linear_arcsine_quartic_coefficients E ha hc0 hs0 hs2 hp
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root (-((b + s) * (a⁻¹ * 2⁻¹))) 2 = q at *
  let r := -((b + -s) * (a⁻¹ * 2⁻¹))
  let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℂ => 1 - (q * x) ^ 2
  let V := fun x : ℂ => 1 - r * x ^ 2
  have hU x : 1 + (b + s) * x ^ 2 * (a⁻¹ * 2⁻¹) = U x := by
    dsimp [U]; rw [mul_pow, hq2]; ring
  have hV x : 1 + (b + -s) * x ^ 2 * (a⁻¹ * 2⁻¹) = V x := by dsimp [V, r]; ring
  have hfac x : A x = a * U x * V x := by dsimp [A, U, V]; rw [hb, hcf]; ring
  have hS : ∀ᶠ x in 𝓝 t, U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane := by
    filter_upwards [hC.1, hC.2] with x hx hy
    constructor
    · rwa [← hU, show 1 + (b + s) * x ^ 2 * (a⁻¹ * 2⁻¹) = (2*a + (b+s)*x^2)*(a⁻¹*2⁻¹) by field_simp [ha]]
    · rwa [← hV, show 1 + (b + -s) * x ^ 2 * (a⁻¹ * 2⁻¹) = (2*a + (b + -s)*x^2)*(a⁻¹*2⁻¹) by field_simp [ha]]
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have key (x : ℂ) (ha' : A x ∈ Complex.slitPlane) (hx : U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_linear_arcsine_quartic ha hq0 hx.1 hx.2 ((hfac x) ▸ ha')
  have arcs := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1.self_of_nhds
  have dom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).2.1.self_of_nhds
  have hqarg : (-s + -b) * (a⁻¹ * 2⁻¹) = -((b + s) * (a⁻¹ * 2⁻¹)) := by ring
  rw [hqarg, hq', hm]
  simp_rw [hU, hV]
  constructor
  · have qd := And.intro (And.intro hD (show a ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined (2 * a) (-1) from Or.inl ha)) hQ
    have hdU : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (U x) 2 :=
      hS.mono fun _ hx => ⟨intValue?_two_complex, Or.inl hx.1⟩
    have hdV : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (V x) 2 :=
      hS.mono fun _ hx => ⟨intValue?_two_complex, Or.inl hx.2⟩
    exact And.intro
      (And.intro (And.intro (And.intro qd.1 hdU) (And.intro qd.1 hdV))
        (And.intro (And.intro qd hF.1) (hA.mono fun _ hx => Or.inl ⟨hq0, Heads.sqrt_ne_zero_of_mem_slitPlane hx⟩)))
      (And.intro (And.intro (And.intro qd arcs) (And.intro hD (Or.inl hbs))) dom)
  · have dF := (key t hA.self_of_nhds hS.self_of_nhds).2.2.1
    refine (dF.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · change _ = (ComplexFunctions.sqrt (A t))⁻¹
      rw [hfac]
    · change _ * _ * (((ComplexFunctions.sqrt (A x))⁻¹) * q⁻¹) * _ = _
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hfac, div_eq_mul_inv, mul_inv]
      ring

private def linearArcsineQuarticSample (s : String) : ℂ := if s = "a" then -2 else 1

private theorem linear_arcsine_quartic_sqrt_nine : ComplexFunctions.sqrt (9 : ℂ) = 3 := by
  rw [complex_sqrt_nine, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

private theorem sample_quartic_near {t : ℂ} (ht : -2 + t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, -2 + x ^ 2 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => -2 + x ^ 2 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)

/-- At `a = -2`, `b = c = 1`, `x = 2`, the body radicand is 18 but the first factor is -3. -/
theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) linearArcsineQuarticSample c := by
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, linear_arcsine_quartic_sqrt_nine, Complex.inv_im, Complex.inv_re, Complex.normSq_apply]
  have ht : -2 + (2 : ℂ) ^ 2 + 2 ^ 4 ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]
  have hF : ∀ᶠ x : ℂ in 𝓝 2, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update linearArcsineQuarticSample "x" x) rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [sample_quartic_near ht] with x hx
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have bad := (h.2 E hE linearArcsineQuarticSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, linear_arcsine_quartic_sqrt_nine] at bad
  have hn := bad.1.1
  norm_num [Complex.mem_slitPlane_iff, Complex.inv_im, Complex.inv_re, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im] at hn

/-- With principal values, the new varying radicand is still on its cut. -/
theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) linearArcsineQuarticSample c := by
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, linear_arcsine_quartic_sqrt_nine, Complex.inv_im, Complex.inv_re, Complex.normSq_apply]
  have ht : -2 + (2 : ℂ) ^ 2 + 2 ^ 4 ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]
  have hF : ∀ᶠ x : ℂ in 𝓝 2, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update linearArcsineQuarticSample "x" x) rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [sample_quartic_near ht] with x hx
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hK : rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.ConstantsAreOffCuts E linearArcsineQuarticSample := by
    constants_off_cuts [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, Complex.cpow_two, linear_arcsine_quartic_sqrt_nine]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE linearArcsineQuarticSample hK hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, linear_arcsine_quartic_sqrt_nine] at bad
  have hn := bad.1.1
  norm_num [Complex.mem_slitPlane_iff, Complex.inv_im, Complex.inv_re, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im] at hn

theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 (2 + Complex.I), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨linearArcsineQuarticSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, linear_arcsine_quartic_sqrt_nine,
      Complex.inv_im, Complex.inv_re, Complex.normSq_apply]
  · have ht : -2 + (2 + Complex.I) ^ 2 + (2 + Complex.I) ^ 4 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]
    filter_upwards [sample_quartic_near ht] with x hx
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, linearArcsineQuarticSample, DefinedWithPowers, evalWithPowers,
      K.pow_two, complex_pow4, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, intValue?_neg_one_complex, hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]

end OSR.Rubi
