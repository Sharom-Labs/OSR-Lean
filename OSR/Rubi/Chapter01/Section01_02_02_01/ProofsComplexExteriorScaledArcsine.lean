module

import OSR.SymbolicDerivative.ComplexLaws
import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.EllipticExteriorScaledArcsine
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsExteriorQuarticRealForms -- shake: keep (proof discovery)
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
def rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [exteriorP, exteriorU, exteriorV] }

def rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem exterior_quartic_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts]
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF cut hcut => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  simp [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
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
theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => exterior_quartic_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two,
    complex_pow4, exteriorP, exteriorU, exteriorV, exteriorScale, exteriorAlpha, exteriorD, exteriorDisc, neg_mul] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hdisc, ha, hc, _⟩ := hc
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
  obtain ⟨hα, hβ, _, hk, fac⟩ := exterior_scaled_arcsine_coefficients ha0 hc0 hD0 hDsq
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
  have hHead : ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain (I.fn .arcsin (x * (I.root (P x) 2)⁻¹)) β :=
    hThree.mono fun x hx => by
      change ComplexEllipticFDomain (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) β
      simpa only [div_eq_mul_inv] using (deps x hx).2.1.self_of_nhds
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
    have hAV : ∀ᶠ x in 𝓝 t, I.root (A x) 2 ≠ 0 ∧ I.root ((2 : ℂ)⁻¹ * V x) 2 ≠ 0 ∨
        T.powDefined (2 * I.root (A x) 2 * I.root ((2 : ℂ)⁻¹ * V x) 2) (-1) :=
      (hA.and hThree).mono fun x hx => Or.inl ⟨sqrt_ne_zero_of_mem_slitPlane hx.1,
        sqrt_ne_zero_of_mem_slitPlane (hv2 x hx.2.2.2).1⟩
    repeat' first | assumption | apply And.intro
  · have hs := hThree.self_of_nhds
    have hAt : k * P t * (P t - t ^ 2) ∈ Complex.slitPlane := fac t ▸ hA.self_of_nhds
    have df := (hasDerivAt_elliptic_scaled_arcsine_ratio hα hk hs.1 hs.2.1 hs.2.2 hAt).1
    refine (df.congr_deriv ?_).congr_of_eventuallyEq (hThree.mono fun x hx => ?_)
    · change (ComplexFunctions.sqrt (k * P t * (P t - t ^ 2)))⁻¹ = (ComplexFunctions.sqrt (A t))⁻¹
      rw [← fac]
    · change ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (2 * P x) *
        ((ComplexFunctions.sqrt ((2 : ℂ)⁻¹ * V x))⁻¹ * ((ComplexFunctions.sqrt (A x))⁻¹ * 2⁻¹)) *
          complexEllipticF (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) β = _
      change _ = ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (U x) /
        (ComplexFunctions.sqrt (k * P x * (P x - x ^ 2)) * ComplexFunctions.sqrt (V x)) *
          complexEllipticF (ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))) β
      have hsi : ComplexFunctions.sqrt ((2 : ℂ)⁻¹) = (ComplexFunctions.sqrt 2)⁻¹ := by
        rw [complex_sqrt_inv_two, complex_sqrt_two_eq_ofReal_sqrt_two, Real.sqrt_inv, Complex.ofReal_inv]
      rw [(hp2 x hx.1).2, (hv2 x hx.2.2).2, ← fac x, hsi]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      generalize ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹) = z
      have hs2 := SymbolicDerivative.FnC.sqrt_sq (2 : ℂ)
      generalize ComplexFunctions.sqrt (2 : ℂ) = s at hs2 ⊢
      calc
        _ = (s ^ 2 * 2⁻¹) * (ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (U x) *
          ((ComplexFunctions.sqrt (A x))⁻¹ * (ComplexFunctions.sqrt (V x))⁻¹) * complexEllipticF z β) := by ring
        _ = _ := by rw [hs2]; ring

/-- Use the quotient-root result: the sign of the split-root result need not agree
    when the middle coefficient is nonreal. Retain the original integer condition. -/
def rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    result := rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.result
    offCutComplex := [exteriorP, exteriorU, exteriorV] }

def rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem exterior_035_conditions {P : Condition → Prop}
    (h : ∀ e ∈ rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.conditions, P e) : ∀ e ∈ rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.conditions, P e := by
  intro e he
  apply h e
  simp only [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm]

theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc t hF
    exact exterior_quartic_cuts_thin E env (exterior_035_conditions hc) t hF
  · intro env hc t hF
    exact rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex.2 E hE |>.2 env (exterior_035_conditions hc) t hF

private def exteriorSample (s : String) : ℂ := if s = "a" then -2 else 1

private theorem exterior_sample_sqrt_nine : ComplexFunctions.sqrt (9 : ℂ) = 3 := by
  have h : Real.sqrt (9 : ℝ) = 3 := by convert Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num) using 1; norm_num
  simpa only [h, Complex.ofReal_ofNat] using complex_sqrt_ofReal (r := 9) (by norm_num)

private theorem exterior_sample_near {t : ℂ} (ht : -2 + t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, -2 + x ^ 2 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => -2 + x ^ 2 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)

private theorem exterior_sample_body (E : HeadInterpretation ℂ) {t : ℂ}
    (ht : -2 + t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorSample "x" x) rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  filter_upwards [exterior_sample_near ht] with x hx
  norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
    intValue?_neg_one_complex, hx, sqrt_ne_zero_of_mem_slitPlane hx]

private theorem exterior_sample_t_sq : ((2 : ℂ) * Complex.I) ^ 2 = -4 := by
  rw [mul_pow, Complex.I_sq]; norm_num

private theorem exterior_sample_t_four : ((2 : ℂ) * Complex.I) ^ 4 = 16 := by
  rw [show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 by intro x; ring, exterior_sample_t_sq]; norm_num

/-- With `a = -2`, `b = c = 1`, `x = 2i` the quartic is 10, but the scaled amplitude root is cut. -/
theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorSample c := by
    norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have ht : -2 + ((2 : ℂ) * Complex.I) ^ 2 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [exterior_sample_t_sq, exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.2 E hE exteriorSample hc _ (exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex,
    exterior_sample_sqrt_nine, exterior_sample_t_sq, exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorSample c := by
    norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have ht : -2 + ((2 : ℂ) * Complex.I) ^ 2 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [exterior_sample_t_sq, exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE exteriorSample (by constants_off_cuts [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample]) hc _ (exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex,
    exterior_sample_sqrt_nine, exterior_sample_t_sq, exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

/-- The same coefficients and point also put the split-root rule's amplitude root on its cut. -/
theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorSample c := by
    norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      exterior_sample_sqrt_nine, show intValue? (3 : ℂ) = some 3 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have ht : -2 + ((2 : ℂ) * Complex.I) ^ 2 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [exterior_sample_t_sq, exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.2 E hE exteriorSample hc _ (exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex,
    exterior_sample_sqrt_nine, exterior_sample_t_sq, exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorSample c := by
    norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      exterior_sample_sqrt_nine, show intValue? (3 : ℂ) = some 3 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have ht : -2 + ((2 : ℂ) * Complex.I) ^ 2 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [exterior_sample_t_sq, exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE exteriorSample (by constants_off_cuts [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorSample]) hc _ (exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex,
    exterior_sample_sqrt_nine, exterior_sample_t_sq, exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

private theorem exterior_sample_good : (-2 + (1 + Complex.I) ^ 2 + (1 + Complex.I) ^ 4 : ℂ) ∈ Complex.slitPlane := by
  exact Or.inr (by norm_num [pow_succ, Complex.mul_re, Complex.mul_im])

private theorem exterior_sample_defined {t : ℂ} (ht : -2 + t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, Defined FieldInterpretation.complex (Function.update exteriorSample "x" x) rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.body := by
  filter_upwards [exterior_sample_near ht] with x hx
  norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, Defined, eval, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, hx, sqrt_ne_zero_of_mem_slitPlane hx,
    show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]

/-- This instance is away from all three cuts, not just in the integrand's domain. -/
theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts env (1 + Complex.I) := by
  refine ⟨exteriorSample, ?_, exterior_sample_defined exterior_sample_good⟩
  norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, Condition.Holds, Defined, eval,
    FieldInterpretation.complex, intValue?_two_complex]

theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts env (1 + Complex.I) := by
  refine ⟨exteriorSample, ?_, exterior_sample_defined exterior_sample_good⟩
  norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorSample, Condition.Holds, Defined, eval,
    FieldInterpretation.complex, intValue?_two_complex, exterior_sample_sqrt_nine,
    show intValue? (3 : ℂ) = some 3 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]

end OSR.Rubi
