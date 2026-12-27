module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.EllipticScaledArcsine
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsExteriorWeightedQuarticRatio -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules014To041OfSqrtQuarticTrinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticExteriorRationalQuartic
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! Complex exterior rational quartic primitives for a positive quadratic ratio. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

/-- Keep the principal-root result away from the real and imaginary axes. -/
def rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := scaledArcsineAxisCuts "x" }

def rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  simpa using PowerDerivativeLaws.pow_int (PowerDerivativeLaws.complexWithHeads E) u (4 : ℤ)

private theorem both_axes_cut_iff {x : ℂ} :
    x ^ 2 ∈ Complex.slitPlane ∧ -(x ^ 2) ∈ Complex.slitPlane ↔ (x ^ 2).im ≠ 0 := by
  simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
  constructor
  · rintro ⟨hr, hs⟩ hi
    exact (not_lt_of_ge (le_of_lt (hr.resolve_right (not_not_intro hi)))) (neg_pos.mp (hs.resolve_right (not_not_intro hi)))
  · exact fun h => ⟨Or.inr h, Or.inr h⟩

/-- The printed two-term elliptic combination differentiates off the axes. -/
theorem rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    (by change AllHeadsHaveMeaning HeadSemantics.complex [Heads.ellipticF, Heads.ellipticE]
        simp [AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticE])
    (fun E _ => branchCutsAreThin_scaledArcsineAxisCuts) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  change E.Admits HeadSemantics.complex [Heads.ellipticF, Heads.ellipticE] at hE
  have HF := EllipticFHeadHasItsMeaning.complex (E := E) (fun s hs => hE s (by simp at hs; simp [hs]))
  have HE := EllipticEHeadHasItsMeaning.complex (E := E) (fun s hs => hE s (by simp at hs; simp [hs]))
  have vF := HF.val
  have dF := HF.dom
  have vE := HE.val
  have dE := HE.dom
  simp [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, scaledArcsineAxisCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, complex_pow4,
    vF, dF, vE, dE] at hc hF hC ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hrel, ha, _, hp, hd, he⟩ := hc
  obtain ⟨hP, hq0, hq2, hy, hAeq, hDeq⟩ := exterior_rational_plus_coefficients E hd hrel hp.2
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root (e * d⁻¹) 2 = q at *
  let Y := fun x : ℂ => (q * x) ^ 2
  let R := fun x : ℂ => Y x - 1
  let S := fun x : ℂ => Y x + 1
  let A := fun x : ℂ => a + c * x ^ 4
  have ha0 : a ≠ 0 := fun h => lt_irrefl (0 : ℝ) (by simpa [h] using ha.2.2)
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hz
    have hne := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hz.imp_left fun h => mul_ne_zero h.1 h.2)
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero L hx fun h => hne (by rw [h, mul_zero]))
  have hRS (x : ℂ) : (-1 + e * d⁻¹ * x ^ 2) = R x ∧ (1 + e * d⁻¹ * x ^ 2) = S x := by
    dsimp only [R, S, Y]
    rw [mul_pow, hq2]
    constructor <;> ring
  have hyN : ∀ᶠ x in 𝓝 t, (Y x).im ≠ 0 := (hC.1.and hC.2).mono fun x hx => (hy x).2 (both_axes_cut_iff.1 hx)
  have hp2 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 2 := by
    change _ ∧ _ ∧ (0 : ℝ) < (2 : ℂ).re
    norm_num
  obtain ⟨hr2, htwo⟩ := L.pos _ hp2
  have hs2 := L.root_ne_zero hr2 htwo
  have hats x (ha' : A x ∈ Complex.slitPlane) (hy' : (Y x).im ≠ 0) :=
    hasDerivAt_elliptic_exterior_rational_plus (neg_ne_zero.mpr ha0) hy' (hAeq x ▸ ha')
  have hArc := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).1.self_of_nhds
  have hDom := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).2.1.self_of_nhds
  simp_rw [fun x => (hRS x).1, fun x => (hRS x).2]
  constructor
  · let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    have hdP : d ≠ 0 ∨ P.powDefined d (-1) := Or.inl hd
    have hD₁ : ∀ᶠ x in 𝓝 t, I.rootDefined (R x) 2 :=
      hyN.mono fun _ hx => ⟨intValue?_two_complex, Or.inl (exterior_rational_plus_cuts hx).1⟩
    have hD₂ : ∀ᶠ x in 𝓝 t, I.rootDefined (S x) 2 :=
      hyN.mono fun _ hx => ⟨intValue?_two_complex, Or.inl (exterior_rational_plus_cuts hx).2.1⟩
    have hdn : ∀ᶠ x in 𝓝 t, d ≠ 0 ∧ I.root (A x) 2 ≠ 0 ∨ P.powDefined (d * I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl ⟨hd, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have hrn : ∀ᶠ x in 𝓝 t, I.root (R x) 2 ≠ 0 ∨ P.powDefined (I.root (R x) 2) (-1) :=
      hyN.mono fun _ hx => Or.inl (sqrt_ne_zero_of_mem_slitPlane (exterior_rational_plus_cuts hx).1)
    have hkn : ∀ᶠ x in 𝓝 t, ((I.root 2 2 ≠ 0 ∧ d ≠ 0) ∧ q ≠ 0) ∧ I.root (A x) 2 ≠ 0 ∨
        P.powDefined (I.root 2 2 * d * q * I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl ⟨⟨⟨hs2, hd⟩, hq0⟩, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have hArc' : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (I.root 2 2 * q * x * (I.root (R x) 2)⁻¹) := by
      change ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (ComplexFunctions.sqrt 2 * q * x * (ComplexFunctions.sqrt (R x))⁻¹)
      simpa only [div_eq_mul_inv] using hArc
    have hDom' : ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain (I.fn .arcsin (I.root 2 2 * q * x * (I.root (R x) 2)⁻¹)) 2⁻¹ := by
      change ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain
        (ComplexFunctions.arcsin (ComplexFunctions.sqrt 2 * q * x * (ComplexFunctions.sqrt (R x))⁻¹)) 2⁻¹
      simpa only [div_eq_mul_inv] using hDom
    have hDomE := hDom'.mono fun x hx => (show ComplexEllipticEDomain (I.fn .arcsin (I.root 2 2 * q * x * (I.root (R x) 2)⁻¹)) 2⁻¹ from hx.1)
    have hRootA : ∀ᶠ x in 𝓝 t, I.rootDefined (A x) 2 := hF.1
    repeat' first | assumption | apply And.intro
  · have dP := (hasDerivAt_exterior_rational_plus_primitives (neg_ne_zero.mpr ha0) hq0
      hyN.self_of_nhds (hAeq t ▸ hA.self_of_nhds)).1.div_const d
    refine (dP.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · change (1 / (S t * ComplexFunctions.sqrt (-a * R t * S t))) / d =
        (ComplexFunctions.sqrt (A t))⁻¹ * (d + e * t ^ 2)⁻¹
      rw [← hAeq, hDeq]
      simp only [div_eq_mul_inv, one_mul, mul_inv]
      ring
    · dsimp only
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg]
      rw [hAeq x]
      generalize ComplexFunctions.sqrt (R x) = ur, ComplexFunctions.sqrt (S x) = us
      generalize ComplexFunctions.sqrt (-a * R x * S x) = ua
      generalize ComplexFunctions.sqrt (2 : ℂ) = s
      generalize ComplexFunctions.arcsin (s * q * x * ur⁻¹) = z
      ring

/-- Keep the principal-root result away from the real and imaginary axes. -/
def rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := scaledArcsineAxisCuts "x" }

def rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads

/-- The printed weighted elliptic form differentiates off the axes. -/
theorem rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => branchCutsAreThin_scaledArcsineAxisCuts) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  have HE := EllipticEHeadHasItsMeaning.complex hE
  have vE := HE.val
  have dE := HE.dom
  simp [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, scaledArcsineAxisCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, complex_pow4,
    vE, dE] at hc hF hC ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hrel, ha, _, hp, hd, he⟩ := hc
  obtain ⟨hP, hq0, hq2, hy, hAeq, hDeq⟩ := exterior_rational_plus_coefficients E hd hrel hp.2
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root (e * d⁻¹) 2 = q at *
  let Y := fun x : ℂ => (q * x) ^ 2
  let R := fun x : ℂ => Y x - 1
  let S := fun x : ℂ => Y x + 1
  let A := fun x : ℂ => a + c * x ^ 4
  have ha0 : a ≠ 0 := fun h => lt_irrefl (0 : ℝ) (by simpa [h] using ha.2.2)
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hz
    have hne := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hz.imp_left fun h => mul_ne_zero h.1 h.2)
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero L hx fun h => hne (by rw [h, mul_zero]))
  have hRS (x : ℂ) : (-1 + e * d⁻¹ * x ^ 2) = R x ∧ (1 + e * d⁻¹ * x ^ 2) = S x := by
    dsimp only [R, S, Y]
    rw [mul_pow, hq2]
    constructor <;> ring
  have hyN : ∀ᶠ x in 𝓝 t, (Y x).im ≠ 0 := (hC.1.and hC.2).mono fun x hx => (hy x).2 (both_axes_cut_iff.1 hx)
  have hp2 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 2 := by
    change _ ∧ _ ∧ (0 : ℝ) < (2 : ℂ).re
    norm_num
  obtain ⟨hr2, htwo⟩ := L.pos _ hp2
  have hs2 := L.root_ne_zero hr2 htwo
  have hats x (ha' : A x ∈ Complex.slitPlane) (hy' : (Y x).im ≠ 0) :=
    hasDerivAt_elliptic_exterior_rational_plus (neg_ne_zero.mpr ha0) hy' (hAeq x ▸ ha')
  have hArc := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).1.self_of_nhds
  have hDom := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).2.1.self_of_nhds
  simp_rw [fun x => (hRS x).1, fun x => (hRS x).2]
  constructor
  · let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    have hdP : d ≠ 0 ∨ P.powDefined d (-1) := Or.inl hd
    have hD₁ : ∀ᶠ x in 𝓝 t, I.rootDefined (R x) 2 :=
      hyN.mono fun _ hx => ⟨intValue?_two_complex, Or.inl (exterior_rational_plus_cuts hx).1⟩
    have hD₂ : ∀ᶠ x in 𝓝 t, I.rootDefined (S x) 2 :=
      hyN.mono fun _ hx => ⟨intValue?_two_complex, Or.inl (exterior_rational_plus_cuts hx).2.1⟩
    have hdn : ∀ᶠ x in 𝓝 t, e ≠ 0 ∧ I.root (A x) 2 ≠ 0 ∨ P.powDefined (e * I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl ⟨he, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have hrn : ∀ᶠ x in 𝓝 t, I.root (R x) 2 ≠ 0 ∨ P.powDefined (I.root (R x) 2) (-1) :=
      hyN.mono fun _ hx => Or.inl (sqrt_ne_zero_of_mem_slitPlane (exterior_rational_plus_cuts hx).1)
    have hkn : ∀ᶠ x in 𝓝 t, ((I.root 2 2 ≠ 0 ∧ e ≠ 0) ∧ q ≠ 0) ∧ I.root (A x) 2 ≠ 0 ∨
        P.powDefined (I.root 2 2 * e * q * I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl ⟨⟨⟨hs2, he⟩, hq0⟩, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have hArc' : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (I.root 2 2 * q * x * (I.root (R x) 2)⁻¹) := by
      change ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (ComplexFunctions.sqrt 2 * q * x * (ComplexFunctions.sqrt (R x))⁻¹)
      simpa only [div_eq_mul_inv] using hArc
    have hDom' : ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain (I.fn .arcsin (I.root 2 2 * q * x * (I.root (R x) 2)⁻¹)) 2⁻¹ := by
      change ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain
        (ComplexFunctions.arcsin (ComplexFunctions.sqrt 2 * q * x * (ComplexFunctions.sqrt (R x))⁻¹)) 2⁻¹
      simpa only [div_eq_mul_inv] using hDom
    have hDomE := hDom'.mono fun x hx => (show ComplexEllipticEDomain (I.fn .arcsin (I.root 2 2 * q * x * (I.root (R x) 2)⁻¹)) 2⁻¹ from hx.1)
    have hRootA : ∀ᶠ x in 𝓝 t, I.rootDefined (A x) 2 := hF.1
    repeat' first | assumption | apply And.intro
  · have dP := (hasDerivAt_exterior_rational_plus_primitives (neg_ne_zero.mpr ha0) hq0
      hyN.self_of_nhds (hAeq t ▸ hA.self_of_nhds)).2.div_const e
    refine (dP.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · change (Y t / (S t * ComplexFunctions.sqrt (-a * R t * S t))) / e =
        t ^ 2 * ((ComplexFunctions.sqrt (A t))⁻¹ * (d + e * t ^ 2)⁻¹)
      rw [← hAeq, hDeq]
      have hyval : Y t = (e * d⁻¹) * t ^ 2 := by dsimp [Y]; rw [mul_pow, hq2]
      rw [hyval]
      change (e * d⁻¹ * t ^ 2) / (S t * ComplexFunctions.sqrt (A t)) / e =
        t ^ 2 * ((ComplexFunctions.sqrt (A t))⁻¹ * (d * S t)⁻¹)
      generalize ComplexFunctions.sqrt (A t) = u, S t = v
      simp only [div_eq_mul_inv, mul_inv]
      field_simp [he]
    · dsimp only
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg]
      rw [hAeq x]
      generalize ComplexFunctions.sqrt (R x) = ur, ComplexFunctions.sqrt (S x) = us
      generalize ComplexFunctions.sqrt (-a * R x * S x) = ua
      generalize ComplexFunctions.sqrt (2 : ℂ) = s
      generalize ComplexFunctions.arcsin (s * q * x * ur⁻¹) = z
      ring

private def exteriorRationalSample (s : String) : ℂ := if s = "a" then -1 else 1

private theorem exterior_rational_sample_body {t : ℂ} (ht : -1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, -1 + x ^ 4 ∈ Complex.slitPlane ∧ 1 + x ^ 2 ≠ 0 := by
  have h := (show ContinuousAt (fun x : ℂ => -1 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)
  refine h.mono fun x hx => ⟨hx, fun hz => ?_⟩
  have h₂ : x ^ 2 = -1 := by linear_combination hz
  apply Complex.slitPlane_ne_zero hx
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h₂]
  norm_num

/-- At `a = -1`, `c = d = e = 1`, `x = 2i`, the quartic radicand is 15 but the amplitude root has radicand −5. -/
theorem rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorRationalSample c := by
    norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorRationalSample "x" x) rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_rational_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.2 E hE exteriorRationalSample hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorRationalSample c := by
    norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorRationalSample "x" x) rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_rational_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE exteriorRationalSample (by constants_off_cuts [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample]) hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 (2 + Complex.I), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨exteriorRationalSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation]
  · have ht : -1 + (2 + Complex.I) ^ 4 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]
    filter_upwards [exterior_rational_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, evalWithPowers,
      K.pow_two, complex_pow4, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, intValue?_neg_one_complex, hx.1, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]

/-- At `a = -1`, `c = d = e = 1`, `x = 2i`, the quartic radicand is 15 but the amplitude root has radicand −5. -/
theorem rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorRationalSample c := by
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorRationalSample "x" x) rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_rational_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.2 E hE exteriorRationalSample hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorRationalSample c := by
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorRationalSample "x" x) rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_rational_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE exteriorRationalSample (by constants_off_cuts [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample]) hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 (2 + Complex.I), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨exteriorRationalSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation]
  · have ht : -1 + (2 + Complex.I) ^ 4 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]
    filter_upwards [exterior_rational_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorRationalSample, DefinedWithPowers, evalWithPowers,
      K.pow_two, complex_pow4, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, intValue?_neg_one_complex, hx.1, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]

end OSR.Rubi
