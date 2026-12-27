module

import OSR.SymbolicDerivative.ComplexLaws
import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.EllipticExteriorScaledArcsine
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsExteriorEllipticERealForms -- shake: keep (proof discovery)
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticScaledArcsine
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! The exterior quartic trinomial uses three normalized slit-plane radicands. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  have h := (PowerDerivativeLaws.complexWithHeads E).pow_int u 4
  push_cast at h
  exact h.trans (by norm_cast)

/-- The printed ratio form uses the amplitude root, the arcsine cut, and the elliptic kernel cut. -/
def rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [exteriorP, exteriorU, exteriorV] }

def rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

private theorem exterior_quartic_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts]
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF cut hcut => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  simp [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, K.pow_two, complex_pow4, neg_mul] at hc hF
  obtain ⟨hd, ha, hc, _⟩ := hc
  have ha0 : env "a" ≠ 0 := fun h => by have q := ha.2.2; rw [h] at q; exact lt_irrefl _ q
  have hc0 : env "c" ≠ 0 := fun h => by have q := hc.2.2; rw [h] at q; exact lt_irrefl _ q
  have hA : ∀ᶠ x in 𝓝 t, env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero L hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  exact exterior_trinomial_cuts E ha0 hc0 hd hA cut hcut

/-- The original quotient-root result differentiates on its exact slit-plane domain. -/
theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => exterior_quartic_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two,
    complex_pow4, exteriorP, exteriorU, exteriorV, exteriorScale, exteriorAlpha, exteriorD, exteriorDisc, neg_mul] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hdisc, ha, hc, _, _, _, _, hrel⟩ := hc
  have ha0 : a ≠ 0 := fun h => by have q := ha.2.2; rw [h] at q; exact lt_irrefl _ q
  have hc0 : c ≠ 0 := fun h => by have q := hc.2.2; rw [h] at q; exact lt_irrefl _ q
  obtain ⟨hDdef, hD0, hDsq⟩ := exterior_discriminant hdisc
  generalize hD : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = D at *
  let α := a / D
  let β := (b + D) / (2 * D)
  let k := D ^ 2 / a
  let P := fun x : ℂ => α + β * x ^ 2
  let U := fun x : ℂ => (P x - x ^ 2) / P x
  let V := fun x : ℂ => α / P x
  let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  obtain ⟨hα, hβ, hβ1, hk, fac⟩ := exterior_scaled_arcsine_coefficients ha0 hc0 hD0 hDsq
  have pval (x : ℂ) : (2 * a + (b + D) * x ^ 2) * (D⁻¹ * 2⁻¹) = P x := by
    dsimp only [P, α, β]
    field_simp
  have pinv (x : ℂ) : 2 * D * (2 * a + (b + D) * x ^ 2)⁻¹ = (P x)⁻¹ := by
    rw [← pval]
    simp only [mul_inv, inv_inv]; ac_rfl
  have uval (x : ℂ) : (2 * a + (b + -D) * x ^ 2) * (2 * a + (b + D) * x ^ 2)⁻¹ = U x := by
    dsimp only [U]
    rw [div_eq_mul_inv, ← pinv, ← pval]
    have h : ((2 * a + (b + D) * x ^ 2) * (D⁻¹ * 2⁻¹) - x ^ 2) * (2 * D) =
        2 * a + (b + -D) * x ^ 2 := by field_simp; ring
    rw [← mul_assoc, h]
  have vval (x : ℂ) : a * (2 * a + (b + D) * x ^ 2)⁻¹ = (2 : ℂ)⁻¹ * V x := by
    dsimp only [V, α]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← pinv]
    generalize (2 * a + (b + D) * x ^ 2)⁻¹ = z
    field_simp
  have rval (x : ℂ) : (2 * a + (b + D) * x ^ 2) * D⁻¹ = 2 * P x := by rw [← pval]; ring
  have βval : (b + D) * (D⁻¹ * 2⁻¹) = β := by dsimp only [β]; rw [div_eq_mul_inv, mul_inv, mul_comm (2 : ℂ)⁻¹]
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero L hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have hTwoC : (2 : ℂ) * c ≠ 0 := mul_ne_zero (by norm_num) hc0
  have hThree : ∀ᶠ x in 𝓝 t, P x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane := by
    filter_upwards [hC.1, hC.2.1, hC.2.2] with x hp hu hv
    have av : a * D⁻¹ * (P x)⁻¹ = V x := rfl
    rw [pval] at hp hu
    rw [pinv] at hu hv
    exact ⟨hp, by simpa only [div_eq_mul_inv, U] using hu, av ▸ hv⟩
  simp_rw [pval, uval, vval, rval, βval]
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let T := PowerExtension.complexWithHeads E
  have dom {z : ℂ} (hz : z ∈ Complex.slitPlane) : I.rootDefined z 2 := ⟨intValue?_two_complex, Or.inl hz⟩
  have scale (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
      (r : ℂ) * z ∈ Complex.slitPlane ∧
        ComplexFunctions.sqrt ((r : ℂ) * z) = ComplexFunctions.sqrt r * ComplexFunctions.sqrt z := by
    have h := hz
    rw [Complex.mem_slitPlane_iff] at h ⊢
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    constructor
    · exact h.elim (fun h => Or.inl (mul_pos hr h)) (fun h => Or.inr (mul_ne_zero hr.ne' h))
    · obtain ⟨hp, he⟩ := mem_slitPlane_and_sqrt_of_pos_mul hr (rfl : (r : ℂ) * z = (r : ℂ) * z)
        (by rw [Complex.mem_slitPlane_iff]; simpa [Complex.mul_re, Complex.mul_im, hr, hr.ne',
          mul_pos_iff_of_pos_left hr] using h)
      exact he
  have hp2 (x : ℂ) (hx : P x ∈ Complex.slitPlane) :
      2 * P x ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt (2 * P x) =
        ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (P x) := by simpa using scale 2 (by norm_num) hx
  have hv2 (x : ℂ) (hx : V x ∈ Complex.slitPlane) :
      (2 : ℂ)⁻¹ * V x ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt ((2 : ℂ)⁻¹ * V x) =
        ComplexFunctions.sqrt (2 : ℂ)⁻¹ * ComplexFunctions.sqrt (V x) := by
    simpa using scale (2 : ℝ)⁻¹ (by norm_num) hx
  have deps x (hx : P x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_scaled_arcsine hx.1 hx.2.1 hx.2.2
  have hArg : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (x * (I.root (P x) 2)⁻¹) := hThree.mono fun x hx => by
    change (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
      (x * (ComplexFunctions.sqrt (P x))⁻¹)
    simpa only [div_eq_mul_inv] using (deps x hx).1.self_of_nhds
  have hHead : ∀ᶠ x in 𝓝 t, ComplexEllipticEDomain (I.fn .arcsin (x * (I.root (P x) 2)⁻¹)) β :=
    hThree.mono fun x hx => by
      change ComplexEllipticEDomain (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) β
      simpa only [div_eq_mul_inv] using (show ComplexEllipticEDomain (ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))) β from (deps x hx).2.1.self_of_nhds.1)
  constructor
  · have hraw : ∀ᶠ x in 𝓝 t, 2 * a + (b + D) * x ^ 2 ≠ 0 ∨
        T.powDefined (2 * a + (b + D) * x ^ 2) (-1) := hThree.mono fun x hx =>
      Or.inl fun hz => Complex.slitPlane_ne_zero hx.1 (by rw [← pval, hz, zero_mul])
    have hDpow : D ≠ 0 ∨ T.powDefined D (-1) := Or.inl hD0
    have h2Dpow : D ≠ 0 ∨ T.powDefined (2 * D) (-1) := Or.inl hD0
    have hP := hThree.mono fun x hx => dom hx.1
    have hU := hThree.mono fun x hx => dom hx.2.1
    have hV := hThree.mono fun x hx => dom (hv2 x hx.2.2).1
    have hP2 := hThree.mono fun x hx => dom (hp2 x hx.1).1
    have hPi : ∀ᶠ x in 𝓝 t, I.root (P x) 2 ≠ 0 ∨ T.powDefined (I.root (P x) 2) (-1) :=
      hThree.mono fun x hx => Or.inl (sqrt_ne_zero_of_mem_slitPlane hx.1)
    have hA' := hF.1
    have h2Cpow : c ≠ 0 ∨ T.powDefined (2 * c) (-1) := Or.inl hc0
    have hAV : ∀ᶠ x in 𝓝 t, (c ≠ 0 ∧ I.root (A x) 2 ≠ 0) ∧ I.root ((2 : ℂ)⁻¹ * V x) 2 ≠ 0 ∨
        T.powDefined (2 * c * I.root (A x) 2 * I.root ((2 : ℂ)⁻¹ * V x) 2) (-1) :=
      (hA.and hThree).mono fun x hx => Or.inl ⟨⟨hc0, sqrt_ne_zero_of_mem_slitPlane hx.1⟩,
        sqrt_ne_zero_of_mem_slitPlane (hv2 x hx.2.2.2).1⟩
    have hAc : ∀ᶠ x in 𝓝 t, c ≠ 0 ∧ I.root (A x) 2 ≠ 0 ∨
        T.powDefined (2 * c * I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl ⟨hc0, sqrt_ne_zero_of_mem_slitPlane hx⟩
    repeat' first | assumption | apply And.intro
  · have hs := hThree.self_of_nhds
    have hAt : k * P t * (P t - t ^ 2) ∈ Complex.slitPlane := fac t ▸ hA.self_of_nhds
    have df := (hasDerivAt_weighted_exterior_scaled_arcsine hα hβ hβ1 hk hs.1 hs.2.1 hs.2.2 hAt).const_mul e
    have cβ : α / β = (b - D) / (2 * c) := by
      have hh : b + D ≠ 0 := fun h => hβ (by simp [β, h])
      dsimp only [α, β]
      field_simp
      linear_combination hDsq
    have cβ1 : α / (β - 1) = (b + D) / (2 * c) := by
      have hh : b - D ≠ 0 := fun h => hβ1 (by rw [sub_eq_zero.mp h]; field_simp; ring)
      have hcβ : β - 1 = (b - D) / (2 * D) := by dsimp only [β]; field_simp; ring
      rw [hcβ]
      dsimp only [α]
      field_simp
      linear_combination hDsq
    have cβ2 : α / (β * (β - 1)) = D / c := by
      rw [← div_div, cβ]
      have hh : b - D ≠ 0 := fun h => hβ1 (by rw [sub_eq_zero.mp h]; field_simp; ring)
      have hcβ : β - 1 = (b - D) / (2 * D) := by dsimp only [β]; field_simp; ring
      rw [hcβ]; field_simp
    refine (df.congr_deriv ?_).congr_of_eventuallyEq (hThree.mono fun x hx => ?_)
    · change e * ((t ^ 2 + α / β) / ComplexFunctions.sqrt (k * P t * (P t - t ^ 2))) =
        (d + e * t ^ 2) * (ComplexFunctions.sqrt (A t))⁻¹
      rw [← fac t, cβ]
      have dd : d = e * (b - D) / (2 * c) := by apply (eq_div_iff hTwoC).2; linear_combination hrel
      rw [dd]
      ring
    · change e * x * (b + D + 2 * c * x ^ 2) * ((ComplexFunctions.sqrt (A x))⁻¹ * (c⁻¹ * 2⁻¹)) +
        -(e * D * ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (2 * P x) *
          ((ComplexFunctions.sqrt ((2 : ℂ)⁻¹ * V x))⁻¹ * ((ComplexFunctions.sqrt (A x))⁻¹ * (c⁻¹ * 2⁻¹))) *
          complexEllipticE (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) β) = _
      change _ = e * (x * (P x - x ^ 2) / ((β - 1) * ComplexFunctions.sqrt (k * P x * (P x - x ^ 2))) -
        (α / (β * (β - 1))) * (ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (U x) /
          (ComplexFunctions.sqrt (k * P x * (P x - x ^ 2)) * ComplexFunctions.sqrt (V x)) *
          complexEllipticE (ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))) β))
      have hsi : ComplexFunctions.sqrt ((2 : ℂ)⁻¹) = (ComplexFunctions.sqrt 2)⁻¹ := by
        rw [complex_sqrt_inv_two, complex_sqrt_two_eq_ofReal_sqrt_two, Real.sqrt_inv, Complex.ofReal_inv]
      have hQ : (P x - x ^ 2) / (β - 1) = x ^ 2 + (b + D) / (2 * c) := by
        rw [← cβ1]
        dsimp only [P]
        field_simp [show β - 1 ≠ 0 from hβ1]
        ring
      rw [(hp2 x hx.1).2, (hv2 x hx.2.2).2, hsi, ← fac x, cβ2,
        show x * (P x - x ^ 2) / ((β - 1) * ComplexFunctions.sqrt (A x)) =
          x * ((P x - x ^ 2) / (β - 1)) / ComplexFunctions.sqrt (A x) by
            simp only [div_eq_mul_inv, mul_inv]; ring, hQ]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      have hs := SymbolicDerivative.FnC.sqrt_sq (2 : ℂ)
      generalize ComplexFunctions.sqrt (2 : ℂ) = s at hs ⊢
      have hss := hs
      rw [pow_two] at hss
      rw [show e * D * ComplexFunctions.sqrt (U x) * (s * ComplexFunctions.sqrt (P x)) *
        (s * (ComplexFunctions.sqrt (V x))⁻¹ * ((ComplexFunctions.sqrt (A x))⁻¹ * (c⁻¹ * 2⁻¹))) =
          (s * s) * (e * D * ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (P x) *
            ((ComplexFunctions.sqrt (V x))⁻¹ * ((ComplexFunctions.sqrt (A x))⁻¹ * (c⁻¹ * 2⁻¹)))) by ring, hss]
      generalize ComplexFunctions.sqrt (A x) = u
      field_simp [hc0]
      ring

private def weightedTrinomialSample (s : String) : ℂ := if s = "a" then -2 else if s = "d" then -1 else 1

private theorem weighted_trinomial_sample_sqrt_nine : ComplexFunctions.sqrt (9 : ℂ) = 3 := by
  have h : Real.sqrt (9 : ℝ) = 3 := by convert Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num) using 1; norm_num
  simpa only [h, Complex.ofReal_ofNat] using complex_sqrt_ofReal (r := 9) (by norm_num)

private theorem weighted_trinomial_sample_near {t : ℂ} (ht : -2 + t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, -2 + x ^ 2 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => -2 + x ^ 2 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)

private theorem weighted_trinomial_sample_body (E : HeadInterpretation ℂ) {t : ℂ}
    (ht : -2 + t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update weightedTrinomialSample "x" x) rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  filter_upwards [weighted_trinomial_sample_near ht] with x hx
  norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
    intValue?_neg_one_complex, hx, sqrt_ne_zero_of_mem_slitPlane hx]

private theorem weighted_trinomial_sample_t_sq : ((2 : ℂ) * Complex.I) ^ 2 = -4 := by
  rw [mul_pow, Complex.I_sq]; norm_num

private theorem weighted_trinomial_sample_t_four : ((2 : ℂ) * Complex.I) ^ 4 = 16 := by
  rw [show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 by intro x; ring, weighted_trinomial_sample_t_sq]; norm_num

/-- With `a = -2`, `b = c = e = 1`, `d = -1`, `x = 2i` the quartic is 10, but the scaled amplitude root is cut. -/
theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) weightedTrinomialSample c := by
    norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      weighted_trinomial_sample_sqrt_nine, intValue?_two_complex]
  have ht : -2 + ((2 : ℂ) * Complex.I) ^ 2 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [weighted_trinomial_sample_t_sq, weighted_trinomial_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.2 E hE weightedTrinomialSample hc _ (weighted_trinomial_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex,
    weighted_trinomial_sample_sqrt_nine, weighted_trinomial_sample_t_sq, weighted_trinomial_sample_t_four, Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) weightedTrinomialSample c := by
    norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      weighted_trinomial_sample_sqrt_nine, intValue?_two_complex]
  have ht : -2 + ((2 : ℂ) * Complex.I) ^ 2 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [weighted_trinomial_sample_t_sq, weighted_trinomial_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE weightedTrinomialSample (by constants_off_cuts [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample]) hc _ (weighted_trinomial_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex,
    weighted_trinomial_sample_sqrt_nine, weighted_trinomial_sample_t_sq, weighted_trinomial_sample_t_four, Complex.mem_slitPlane_iff] at bad

private theorem weighted_trinomial_sample_good : (-2 + (1 + Complex.I) ^ 2 + (1 + Complex.I) ^ 4 : ℂ) ∈ Complex.slitPlane := by
  exact Or.inr (by norm_num [pow_succ, Complex.mul_re, Complex.mul_im])

private theorem weighted_trinomial_sample_defined {t : ℂ} (ht : -2 + t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, Defined FieldInterpretation.complex (Function.update weightedTrinomialSample "x" x) rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
  filter_upwards [weighted_trinomial_sample_near ht] with x hx
  norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample, Defined, eval, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, hx, sqrt_ne_zero_of_mem_slitPlane hx,
    show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]

/-- This instance is away from all three cuts, not just in the integrand's domain. -/
theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts env (1 + Complex.I) := by
  refine ⟨weightedTrinomialSample, ?_, weighted_trinomial_sample_defined weighted_trinomial_sample_good⟩
  norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialSample, Condition.Holds, Defined, eval,
    FieldInterpretation.complex, intValue?_two_complex, weighted_trinomial_sample_sqrt_nine]

end OSR.Rubi
