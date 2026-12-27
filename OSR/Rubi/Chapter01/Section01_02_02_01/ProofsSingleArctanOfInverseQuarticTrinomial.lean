module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.EllipticSingleArctanQuartic
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! # Complex inverse quartic primitives with a single arctangent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed result where the arctangent and the elliptic kernel avoid their cuts. -/
def rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [quarticArctanEllipticCut false, quarticArctanCut false] }

def rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  simpa using PowerDerivativeLaws.pow_int (PowerDerivativeLaws.complexWithHeads E) u (4 : ℤ)

private theorem factored_quartic_37_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts]
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  refine branchCutsAreThin_of_single_arctan_quartic ?_
  intro env h
  simp [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at h
  generalize ha' : env "a" = a, hb' : env "b" = b, hc' : env "c" = c at *
  obtain ⟨hΔ, ha, _, hc, hpos⟩ := h
  obtain ⟨hD, hΔ0⟩ := R.pos _ hΔ
  have hs2 := R.sq _ hD
  have hs0 := R.root_ne_zero hD hΔ0
  generalize hs' : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = s at *
  obtain ⟨hQ, hq0, hr0, hm0, hbs, hq2, hb, hcf, hm⟩ := single_arctan_quartic_coefficients E ha hc hs0 hs2 hpos.2
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root ((b + s) * (a⁻¹ * 2⁻¹)) 2 = q at *
  let r := (b - s) * (a⁻¹ * 2⁻¹)
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let W := fun x : ℂ => 1 + r * x ^ 2
  have hU x : 2 * a + (b + s) * x ^ 2 = 2 * a * U x := by dsimp [U]; rw [mul_pow, hq2]; field_simp [ha]
  have hW x : 2 * a + (b + -s) * x ^ 2 = 2 * a * W x := by dsimp [W, r]; field_simp [ha]; ring
  refine ⟨q, 2 * s * (b + s)⁻¹, hq0, hm0, ?_, ?_⟩
  · intro x
    simp [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, ha', hb', hc', hD, hs', hU, ha, U]
    field_simp [ha]
  · intro x hx
    change U x ≠ 0 at hx
    have hne := mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha) hx
    constructor
    · simp [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, quarticArctanEllipticCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
        DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, ha', hb', hc', hD, hs', hU, hne]
    · simp [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, quarticArctanEllipticCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
        evalWithPowers, K.pow_neg_one, K.pow_two, ha', hb', hc', hs', hU, hW]
      rw [show (2 * a * W x) * ((U x)⁻¹ * (a⁻¹ * 2⁻¹)) = W x / U x by
        rw [div_eq_mul_inv]; field_simp [ha, hx]]
      rw [single_arctan_quartic_radicand hq0 hx, hm]

/-- The printed primitive differentiates on the domain of its two branch radicands. -/
theorem rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => factored_quartic_37_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two, complex_pow4] at hc hF hC ⊢
  simp [quarticArctanCut, quarticArctanEllipticCut, quarticArctanFactor, quarticArctanCoefficient,
    quarticArctanDiscriminant, evalWithPowers, K.pow_neg_one, K.pow_two] at hC
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hΔ, ha, _, hc0, hpos⟩ := hc
  obtain ⟨hD, hΔ0⟩ := R.pos _ hΔ
  have hs2 := R.sq _ hD
  have hs0 := R.root_ne_zero hD hΔ0
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = s at *
  obtain ⟨hQ, hq0, hr0, hm0, hbs, hq2, hb, hcf, hm⟩ := single_arctan_quartic_coefficients E ha hc0 hs0 hs2 hpos.2
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((b + s) * (a⁻¹ * 2⁻¹)) 2 = q at *
  let r := (b - s) * (a⁻¹ * 2⁻¹)
  let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let W := fun x : ℂ => 1 + r * x ^ 2
  let V := fun x : ℂ => W x / U x
  have hU x : 2 * a + (b + s) * x ^ 2 = 2 * a * U x := by dsimp [U]; rw [mul_pow, hq2]; field_simp [ha]
  have hW x : 2 * a + (b + -s) * x ^ 2 = 2 * a * W x := by dsimp [W, r]; field_simp [ha]; ring
  have hfac x : A x = a * U x * W x := by dsimp [A, U, W]; rw [hb, hcf]; ring
  have hUA x : (2 * a + (b + s) * x ^ 2) * (a⁻¹ * 2⁻¹) = U x := by rw [hU]; field_simp [ha]
  have hVA x : (2 * a + (b + -s) * x ^ 2) * (2 * a + (b + s) * x ^ 2)⁻¹ = V x := by
    rw [hU, hW]; dsimp only [V]; rw [div_eq_mul_inv, mul_inv, mul_inv]; field_simp [ha]
  have hS : ∀ᶠ x in 𝓝 t, V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane := by
    simpa only [hUA, hVA] using hC.1.and hC.2
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have key (x : ℂ) (hxA : A x ∈ Complex.slitPlane) (hx : V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_single_arctan_quartic ha hq0 hr0 hx.2 ((hfac x) ▸ hxA) hx.1
  have hdom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1
  constructor
  · have qd := And.intro (And.intro hD (show a ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined (2 * a) (-1) from Or.inl ha)) hQ
    have hVd : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined
        ((2 * a + (b + -s) * x ^ 2) * (2 * a + (b + s) * x ^ 2)⁻¹) 2 :=
      hS.mono fun x hx => ⟨intValue?_two_complex, Or.inl (by rw [hVA]; exact hx.1)⟩
    refine ⟨⟨⟨hD, ⟨hD, hS.mono fun x hx => Or.inl (by rw [hU]; exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (Complex.slitPlane_ne_zero hx.2))⟩,
      hVd⟩, ⟨qd, hF.1⟩, hA.mono fun _ hx => Or.inl ⟨⟨ha, hq0⟩, Heads.sqrt_ne_zero_of_mem_slitPlane hx⟩⟩,
      ⟨⟨qd, hS.mono fun _ hx => hx.2⟩, hD, Or.inl hbs⟩, ?_⟩
    rw [hm]
    exact hdom
  · have dF := (key t hA.self_of_nhds hS.self_of_nhds).2.1
    refine dF.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hv, hVA, hm]
      rw [hU, ← hfac]
      generalize ComplexFunctions.sqrt (A x) = w, ComplexFunctions.sqrt (V x) = z
      generalize Heads.complexEllipticF (ComplexFunctions.arctan (q * x)) (1 - r / q ^ 2) = ell
      field_simp [ha, hq0]
      dsimp [U]
      ring
    · exact congrArg (fun z => (ComplexFunctions.sqrt z)⁻¹) (hfac t).symm

/-- Keep the printed result where the arctangent and the elliptic kernel avoid their cuts. -/
def rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [quarticArctanEllipticCut true, quarticArctanCut true] }

def rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem factored_quartic_38_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts]
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  refine branchCutsAreThin_of_single_arctan_quartic ?_
  intro env h
  simp [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at h
  generalize ha' : env "a" = a, hb' : env "b" = b, hc' : env "c" = c at *
  obtain ⟨hΔ, ha, _, hc, hpos⟩ := h
  obtain ⟨hD, hΔ0⟩ := R.pos _ hΔ
  have hs2 := R.sq _ hD
  have hs0 := R.root_ne_zero hD hΔ0
  generalize hs' : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = s at *
  obtain ⟨hQ, hq0, hr0, hm0, hbs, hq2, hb, hcf, hm⟩ := single_arctan_quartic_coefficients E (s := -s) ha hc (neg_ne_zero.mpr hs0) (by simpa using hs2) hpos.2
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root ((b + -s) * (a⁻¹ * 2⁻¹)) 2 = q at *
  simp only [sub_neg_eq_add, mul_neg, neg_mul] at hb hcf hm hr0
  let r := (b + s) * (a⁻¹ * 2⁻¹)
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let W := fun x : ℂ => 1 + r * x ^ 2
  have hU x : 2 * a + (b + -s) * x ^ 2 = 2 * a * U x := by dsimp [U]; rw [mul_pow, hq2]; field_simp [ha]
  have hW x : 2 * a + (b + s) * x ^ 2 = 2 * a * W x := by dsimp [W, r]; field_simp [ha]
  refine ⟨q, -(2 * s) * (b + -s)⁻¹, hq0, (by simpa only [mul_neg, neg_mul] using hm0), ?_, ?_⟩
  · intro x
    simp [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, ha', hb', hc', hD, hs', hU, ha, U]
    field_simp [ha]
  · intro x hx
    change U x ≠ 0 at hx
    have hne := mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha) hx
    constructor
    · simp [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, quarticArctanEllipticCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
        DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, ha', hb', hc', hD, hs', hU, hne]
    · simp [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, quarticArctanEllipticCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
        evalWithPowers, K.pow_neg_one, K.pow_two, ha', hb', hc', hs', hU, hW]
      rw [show (2 * a * W x) * ((U x)⁻¹ * (a⁻¹ * 2⁻¹)) = W x / U x by
        rw [div_eq_mul_inv]; field_simp [ha, hx]]
      rw [single_arctan_quartic_radicand hq0 hx]
      have hmx27 : -(2 * s * (b + -s)⁻¹) = 1 - r / q ^ 2 := hm
      rw [← hmx27, neg_mul, sub_neg_eq_add]

/-- The printed primitive differentiates on the domain of its two branch radicands. -/
theorem rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => factored_quartic_38_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two, complex_pow4] at hc hF hC ⊢
  simp [quarticArctanCut, quarticArctanEllipticCut, quarticArctanFactor, quarticArctanCoefficient,
    quarticArctanDiscriminant, evalWithPowers, K.pow_neg_one, K.pow_two] at hC
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hΔ, ha, _, hc0, hpos⟩ := hc
  obtain ⟨hD, hΔ0⟩ := R.pos _ hΔ
  have hs2 := R.sq _ hD
  have hs0 := R.root_ne_zero hD hΔ0
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = s at *
  obtain ⟨hQ, hq0, hr0, hm0, hbs, hq2, hb, hcf, hm⟩ := single_arctan_quartic_coefficients E (s := -s) ha hc0 (neg_ne_zero.mpr hs0) (by simpa using hs2) hpos.2
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((b + -s) * (a⁻¹ * 2⁻¹)) 2 = q at *
  simp only [sub_neg_eq_add, mul_neg, neg_mul] at hb hcf hm hr0
  let r := (b + s) * (a⁻¹ * 2⁻¹)
  let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let W := fun x : ℂ => 1 + r * x ^ 2
  let V := fun x : ℂ => W x / U x
  have hU x : 2 * a + (b + -s) * x ^ 2 = 2 * a * U x := by dsimp [U]; rw [mul_pow, hq2]; field_simp [ha]
  have hW x : 2 * a + (b + s) * x ^ 2 = 2 * a * W x := by dsimp [W, r]; field_simp [ha]
  have hfac x : A x = a * U x * W x := by dsimp [A, U, W]; rw [hb, hcf]; ring
  have hUA x : (2 * a + (b + -s) * x ^ 2) * (a⁻¹ * 2⁻¹) = U x := by rw [hU]; field_simp [ha]
  have hVA x : (2 * a + (b + s) * x ^ 2) * (2 * a + (b + -s) * x ^ 2)⁻¹ = V x := by
    rw [hU, hW]; dsimp only [V]; rw [div_eq_mul_inv, mul_inv, mul_inv]; field_simp [ha]
  have hS : ∀ᶠ x in 𝓝 t, V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane := by
    simpa only [hUA, hVA] using hC.1.and hC.2
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have key (x : ℂ) (hxA : A x ∈ Complex.slitPlane) (hx : V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_single_arctan_quartic ha hq0 hr0 hx.2 ((hfac x) ▸ hxA) hx.1
  have hdom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1
  constructor
  · have qd := And.intro (And.intro hD (show a ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined (2 * a) (-1) from Or.inl ha)) hQ
    have hVd : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined
        ((2 * a + (b + s) * x ^ 2) * (2 * a + (b + -s) * x ^ 2)⁻¹) 2 :=
      hS.mono fun x hx => ⟨intValue?_two_complex, Or.inl (by rw [hVA]; exact hx.1)⟩
    refine ⟨⟨⟨hD, ⟨hD, hS.mono fun x hx => Or.inl (by rw [hU]; exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (Complex.slitPlane_ne_zero hx.2))⟩,
      hVd⟩, ⟨qd, hF.1⟩, hA.mono fun _ hx => Or.inl ⟨⟨ha, hq0⟩, Heads.sqrt_ne_zero_of_mem_slitPlane hx⟩⟩,
      ⟨⟨qd, hS.mono fun _ hx => hx.2⟩, hD, Or.inl hbs⟩, ?_⟩
    simpa only [← hm, neg_mul, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using hdom
  · have dF := (key t hA.self_of_nhds hS.self_of_nhds).2.1
    refine dF.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hv, hVA, ← hm]
      rw [hU, ← hfac]
      generalize ComplexFunctions.sqrt (A x) = w, ComplexFunctions.sqrt (V x) = z
      generalize Heads.complexEllipticF (ComplexFunctions.arctan (q * x)) (1 - r / q ^ 2) = ell
      field_simp [ha, hq0]
      dsimp [U]
      ring
    · exact congrArg (fun z => (ComplexFunctions.sqrt z)⁻¹) (hfac t).symm

private def factoredQuarticArctanSample (s : String) : ℂ := if s = "b" then 5 else if s = "c" then 4 else 1

private theorem factored_quartic_arctan_sqrt_nine : ComplexFunctions.sqrt (9 : ℂ) = 3 := by
  rw [complex_sqrt_nine, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

private theorem factored_quartic_arctan_sqrt_four : ComplexFunctions.sqrt (4 : ℂ) = 2 := by
  rw [complex_sqrt_four, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

private theorem factored_quartic_sample_body (E : HeadInterpretation ℂ) {t : ℂ}
    (ht : 1 + 5 * t ^ 2 + 4 * t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update factoredQuarticArctanSample "x" x) rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hA : ContinuousAt (fun x : ℂ => 1 + 5 * x ^ 2 + 4 * x ^ 4) t := by fun_prop
  filter_upwards [hA.eventually (Complex.isOpen_slitPlane.mem_nhds ht)] with x hx
  norm_num [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, DefinedWithPowers, evalWithPowers, factoredQuarticArctanSample, K.pow_two, K.pow_neg_one,
    complex_pow4, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
    hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  exact Or.inl hx

private theorem factored_quartic_sample_cuts (E : HeadInterpretation ℂ) (neg : Bool) :
    ∀ᶠ x : ℂ in 𝓝 0,
      ∀ e ∈ [quarticArctanEllipticCut neg, quarticArctanCut neg],
        DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update factoredQuarticArctanSample "x" x) e ∧
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update factoredQuarticArctanSample "x" x) e ∈ Complex.slitPlane := by
  have K := PowerDerivativeLaws.complexWithHeads E
  let p : ℂ := if neg then 2 else 8
  let r : ℂ := if neg then 8 else 2
  let G := fun x : ℂ => 2 + p * x ^ 2
  let V := fun x : ℂ => (2 + r * x ^ 2) * (G x)⁻¹
  let U := fun x : ℂ => G x * 2⁻¹
  have hG : ∀ᶠ x in 𝓝 0, G x ≠ 0 :=
    (show ContinuousAt G 0 by dsimp [G]; fun_prop).eventually_ne (by simp [G])
  have hu : ∀ᶠ x in 𝓝 0, U x ∈ Complex.slitPlane :=
    (show ContinuousAt U 0 by dsimp [U, G]; fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp [U, G, Complex.one_mem_slitPlane]))
  have hv : ∀ᶠ x in 𝓝 0, V x ∈ Complex.slitPlane :=
    (show ContinuousAt V 0 by dsimp [V, G]; fun_prop (disch := norm_num)).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp [V, G, Complex.one_mem_slitPlane]))
  filter_upwards [hG, hu, hv] with x hg hu hv
  cases neg <;>
    norm_num [quarticArctanCut, quarticArctanEllipticCut, quarticArctanFactor, quarticArctanCoefficient,
      quarticArctanDiscriminant, DefinedWithPowers, evalWithPowers, factoredQuarticArctanSample, K.pow_two,
      K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, factored_quartic_arctan_sqrt_nine, U, V, G, p, r] at hg hu hv ⊢ <;>
    simp [hv, hg] <;> simpa only [one_div] using hu

private theorem factored_quartic_sample_37_conditions (E : HeadInterpretation ℂ) :
    ∀ c ∈ rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) factoredQuarticArctanSample c := by
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_two_complex, factored_quartic_arctan_sqrt_nine]

/-- At `a = 1`, `b = 5`, `c = 4`, and `x = 2i`, the body radicand is 45 but the
arctangent's radicand is -15. -/
theorem rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + 5 * t ^ 2 + 4 * t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have hF := factored_quartic_sample_body E ht
  have bad := (h.2 E hE factoredQuarticArctanSample (factored_quartic_sample_37_conditions E) t hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, factored_quartic_arctan_sqrt_nine,
    factored_quartic_arctan_sqrt_four] at bad
  have hbad : 1 + (2 * t) ^ 2 ∈ Complex.slitPlane := bad.2.1
  rw [mul_pow, h2] at hbad
  norm_num [Complex.mem_slitPlane_iff] at hbad

/-- With principal values, the new varying radicand is still on its cut. -/
theorem rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + 5 * t ^ 2 + 4 * t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have hF := factored_quartic_sample_body E ht
  have hK : rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.ConstantsAreOffCuts E factoredQuarticArctanSample := by
    constants_off_cuts [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, Complex.cpow_two, factored_quartic_arctan_sqrt_nine, factored_quartic_arctan_sqrt_four]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE factoredQuarticArctanSample hK (factored_quartic_sample_37_conditions E) t hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, factored_quartic_arctan_sqrt_nine,
    factored_quartic_arctan_sqrt_four] at bad
  have hbad : 1 + (2 * t) ^ 2 ∈ Complex.slitPlane := bad.2.1
  rw [mul_pow, h2] at hbad
  norm_num [Complex.mem_slitPlane_iff] at hbad

theorem rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.body rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨factoredQuarticArctanSample, factored_quartic_sample_37_conditions E, ?_⟩
  filter_upwards [factored_quartic_sample_body E (t := 0) (by simp [Complex.one_mem_slitPlane]),
    factored_quartic_sample_cuts E false] with x hx hc
  exact (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hx, hc⟩

private theorem factored_quartic_sample_38_conditions (E : HeadInterpretation ℂ) :
    ∀ c ∈ rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) factoredQuarticArctanSample c := by
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_two_complex, factored_quartic_arctan_sqrt_nine]

/-- At `a = 1`, `b = 5`, `c = 4`, and `x = 2i`, the body radicand is 45 but the
arctangent's radicand is -3. -/
theorem rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + 5 * t ^ 2 + 4 * t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have hF := factored_quartic_sample_body E ht
  have bad := (h.2 E hE factoredQuarticArctanSample (factored_quartic_sample_38_conditions E) t hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, factored_quartic_arctan_sqrt_nine,
    show ComplexFunctions.sqrt (1 : ℂ) = 1 by simp [ComplexFunctions.sqrt]] at bad
  have hbad : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.1
  rw [h2] at hbad
  norm_num [Complex.mem_slitPlane_iff] at hbad

/-- With principal values, the new varying radicand is still on its cut. -/
theorem rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm .complex := by
  intro h
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + 5 * t ^ 2 + 4 * t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have hF := factored_quartic_sample_body E ht
  have hK : rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.ConstantsAreOffCuts E factoredQuarticArctanSample := by
    constants_off_cuts [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, Complex.cpow_two, factored_quartic_arctan_sqrt_nine]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE factoredQuarticArctanSample hK (factored_quartic_sample_38_conditions E) t hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, factoredQuarticArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, factored_quartic_arctan_sqrt_nine,
    show ComplexFunctions.sqrt (1 : ℂ) = 1 by simp [ComplexFunctions.sqrt]] at bad
  have hbad : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.1
  rw [h2] at hbad
  norm_num [Complex.mem_slitPlane_iff] at hbad

theorem rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.body rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨factoredQuarticArctanSample, factored_quartic_sample_38_conditions E, ?_⟩
  filter_upwards [factored_quartic_sample_body E (t := 0) (by simp [Complex.one_mem_slitPlane]),
    factored_quartic_sample_cuts E true] with x hx hc
  exact (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hx, hc⟩

end OSR.Rubi
