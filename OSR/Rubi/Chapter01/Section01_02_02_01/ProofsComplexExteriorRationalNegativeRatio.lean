module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsComplexExteriorRationalQuartic -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticExteriorRationalNegativeRatio
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! Complex exterior rational quartic primitives for a positive quadratic ratio. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

/-- Keep the principal-root result off the nonpositive-real cut of `x²`. -/
def rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [(Expr.var "x").pow (.int 2)] }

def rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  simpa using PowerDerivativeLaws.pow_int (PowerDerivativeLaws.complexWithHeads E) u (4 : ℤ)

private theorem square_cut_thin {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" cs F [(Expr.var "x").pow (.int 2)] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t _ e he => ?_
  simp only [List.mem_singleton] at he
  subst e
  have K := PowerDerivativeLaws.complexWithHeads E
  exact ⟨.of_forall (fun _ => by simp [DefinedWithPowers, evalWithPowers]),
    (HasNonzeroDerivativeNear.sq t).congr (fun _ => by simp [evalWithPowers, K.pow_two])⟩

/-- The printed negative-ratio primitive differentiates off the cut of `x²`. -/
theorem rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => square_cut_thin) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  have HE := EllipticEHeadHasItsMeaning.complex hE
  have vE := HE.val
  have dE := HE.dom
  simp [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, complex_pow4,
    vE, dE] at hc hF hC ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hrel, ha, _, hp, hd, he⟩ := hc
  obtain ⟨hCp, haC, hP, hq0, hq2, hy, hAeq, hDeq⟩ := exterior_rational_negative_ratio_coefficients E ha hd hrel hp.2
  let C := -a.re
  change 0 < C at hCp
  change a = -(C : ℂ) at haC
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root (-(e * d⁻¹)) 2 = q at *
  let Y := fun x : ℂ => (q * x) ^ 2
  let R := fun x : ℂ => Y x - 1
  let S := fun x : ℂ => Y x + 1
  let A := fun x : ℂ => a + c * x ^ 4
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hz
    have hne := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hz.imp_left fun h => mul_ne_zero h.1 h.2)
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero L hx fun h => hne (by rw [h, mul_zero]))
  have hY x : -(e * d⁻¹ * x ^ 2) = Y x := by dsimp only [Y]; rw [mul_pow, hq2]; ring
  have hR x : -1 + -(e * d⁻¹ * x ^ 2) = R x := by rw [hY]; dsimp only [R]; ring
  have hyN : ∀ᶠ x in 𝓝 t, Y x ∈ Complex.slitPlane := hC.mono fun x hx => (hy x).2 hx
  have hkarg : -(2 * a) = 2 * (C : ℂ) := by rw [haC]; ring
  have hk : 2 * (C : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num [Complex.mul_re]; positivity)
  have hats x (ha' : A x ∈ Complex.slitPlane) (hy' : Y x ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_exterior_rational_negative_ratio hCp hq0 hy' (hAeq x ▸ ha')
  have hArc := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).1.self_of_nhds
  have hDom := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).2.1.self_of_nhds
  simp_rw [hR, hY, hkarg]
  constructor
  · let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let k := ComplexFunctions.sqrt (2 * (C : ℂ))
    have hdP : d ≠ 0 ∨ P.powDefined d (-1) := Or.inl hd
    have hkD : I.rootDefined (2 * (C : ℂ)) 2 := ⟨intValue?_two_complex, Or.inl hk⟩
    have hYD : ∀ᶠ x in 𝓝 t, I.rootDefined (Y x) 2 :=
      hyN.mono fun _ hx => ⟨intValue?_two_complex, Or.inl hx⟩
    have hRD : ∀ᶠ x in 𝓝 t, I.rootDefined (R x) 2 := (hA.and hyN).mono fun x hx =>
      ⟨intValue?_two_complex, Or.inl (exterior_rational_negative_ratio_cuts hCp (hAeq x ▸ hx.1) hx.2).1⟩
    have hRootA : ∀ᶠ x in 𝓝 t, I.rootDefined (A x) 2 := hF.1
    have hdn : ∀ᶠ x in 𝓝 t, d ≠ 0 ∧ I.root (A x) 2 ≠ 0 ∨ P.powDefined (d * I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl ⟨hd, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have han : ∀ᶠ x in 𝓝 t, I.root (A x) 2 ≠ 0 ∨ P.powDefined (I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl (sqrt_ne_zero_of_mem_slitPlane hx)
    have hkn : ∀ᶠ x in 𝓝 t, (d ≠ 0 ∧ k ≠ 0) ∧ I.root (Y x) 2 ≠ 0 ∨
        P.powDefined (d * k * I.root (Y x) 2) (-1) :=
      hyN.mono fun _ hx => Or.inl ⟨⟨hd, sqrt_ne_zero_of_mem_slitPlane hk⟩, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have hArc' : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (k * I.root (R x) 2 * (I.root (A x) 2)⁻¹) := by
      change ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (k * ComplexFunctions.sqrt (R x) * (ComplexFunctions.sqrt (A x))⁻¹)
      filter_upwards [hArc] with x hx
      change (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (k * ComplexFunctions.sqrt (R x) / ComplexFunctions.sqrt ((C : ℂ) * R x * S x)) at hx
      rw [← hAeq x] at hx
      simpa only [div_eq_mul_inv] using hx
    have hDom' : ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain
        (I.fn .arcsin (k * I.root (R x) 2 * (I.root (A x) 2)⁻¹)) 2⁻¹ := by
      change ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain
        (ComplexFunctions.arcsin (k * ComplexFunctions.sqrt (R x) * (ComplexFunctions.sqrt (A x))⁻¹)) 2⁻¹
      filter_upwards [hDom] with x hx
      change ComplexEllipticFDomain
        (ComplexFunctions.arcsin (k * ComplexFunctions.sqrt (R x) / ComplexFunctions.sqrt ((C : ℂ) * R x * S x))) 2⁻¹ at hx
      rw [← hAeq x] at hx
      simpa only [div_eq_mul_inv] using hx
    have hDomE := hDom'.mono fun x hx => (show ComplexEllipticEDomain (I.fn .arcsin
      (k * I.root (R x) 2 * (I.root (A x) 2)⁻¹)) 2⁻¹ from hx.1)
    repeat' first | assumption | apply And.intro
  · have dP := (hasDerivAt_exterior_rational_negative_ratio_primitives hCp hq0 hyN.self_of_nhds
      (hAeq t ▸ hA.self_of_nhds)).1.div_const d
    refine (dP.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · change -(1 / (R t * ComplexFunctions.sqrt ((C : ℂ) * R t * S t))) / d =
        (ComplexFunctions.sqrt (A t))⁻¹ * (d + e * t ^ 2)⁻¹
      rw [← hAeq, hDeq]
      simp only [div_eq_mul_inv, one_mul, mul_inv, neg_inv]
      ring
    · dsimp only
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg]
      rw [hAeq x]
      generalize ComplexFunctions.sqrt (R x) = ur, ComplexFunctions.sqrt (Y x) = uy
      generalize ComplexFunctions.sqrt ((C : ℂ) * R x * S x) = ua
      generalize ComplexFunctions.sqrt (2 * (C : ℂ)) = k
      generalize ComplexFunctions.arcsin (k * ur * ua⁻¹) = z
      ring

/-- Keep the principal-root result off the nonpositive-real cut of `x²`. -/
def rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [(Expr.var "x").pow (.int 2)] }

def rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads

/-- The printed negative-ratio primitive differentiates off the cut of `x²`. -/
theorem rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    (by change AllHeadsHaveMeaning HeadSemantics.complex [Heads.ellipticF, Heads.ellipticE]
        simp [AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticE])
    (fun E _ => square_cut_thin) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  change E.Admits HeadSemantics.complex [Heads.ellipticF, Heads.ellipticE] at hE
  have HF := EllipticFHeadHasItsMeaning.complex (E := E) (fun s hs => hE s (by simp at hs; simp [hs]))
  have HE := EllipticEHeadHasItsMeaning.complex (E := E) (fun s hs => hE s (by simp at hs; simp [hs]))
  have vF := HF.val
  have dF := HF.dom
  have vE := HE.val
  have dE := HE.dom
  simp [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, complex_pow4,
    vF, dF, vE, dE] at hc hF hC ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hrel, ha, _, hp, hd, he⟩ := hc
  obtain ⟨hCp, haC, hP, hq0, hq2, hy, hAeq, hDeq⟩ := exterior_rational_negative_ratio_coefficients E ha hd hrel hp.2
  let C := -a.re
  change 0 < C at hCp
  change a = -(C : ℂ) at haC
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root (-(e * d⁻¹)) 2 = q at *
  let Y := fun x : ℂ => (q * x) ^ 2
  let R := fun x : ℂ => Y x - 1
  let S := fun x : ℂ => Y x + 1
  let A := fun x : ℂ => a + c * x ^ 4
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hz
    have hne := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hz.imp_left fun h => mul_ne_zero h.1 h.2)
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero L hx fun h => hne (by rw [h, mul_zero]))
  have hY x : -(e * d⁻¹ * x ^ 2) = Y x := by dsimp only [Y]; rw [mul_pow, hq2]; ring
  have hR x : -1 + -(e * d⁻¹ * x ^ 2) = R x := by rw [hY]; dsimp only [R]; ring
  have hyN : ∀ᶠ x in 𝓝 t, Y x ∈ Complex.slitPlane := hC.mono fun x hx => (hy x).2 hx
  have hkarg : -(2 * a) = 2 * (C : ℂ) := by rw [haC]; ring
  have hk : 2 * (C : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num [Complex.mul_re]; positivity)
  have hats x (ha' : A x ∈ Complex.slitPlane) (hy' : Y x ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_exterior_rational_negative_ratio hCp hq0 hy' (hAeq x ▸ ha')
  have hArc := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).1.self_of_nhds
  have hDom := (hA.and hyN).mono fun x hx => (hats x hx.1 hx.2).2.1.self_of_nhds
  simp_rw [hR, hY, hkarg]
  constructor
  · let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let k := ComplexFunctions.sqrt (2 * (C : ℂ))
    have hdP : d ≠ 0 ∨ P.powDefined d (-1) := Or.inl hd
    have hkD : I.rootDefined (2 * (C : ℂ)) 2 := ⟨intValue?_two_complex, Or.inl hk⟩
    have hYD : ∀ᶠ x in 𝓝 t, I.rootDefined (Y x) 2 :=
      hyN.mono fun _ hx => ⟨intValue?_two_complex, Or.inl hx⟩
    have hRD : ∀ᶠ x in 𝓝 t, I.rootDefined (R x) 2 := (hA.and hyN).mono fun x hx =>
      ⟨intValue?_two_complex, Or.inl (exterior_rational_negative_ratio_cuts hCp (hAeq x ▸ hx.1) hx.2).1⟩
    have hRootA : ∀ᶠ x in 𝓝 t, I.rootDefined (A x) 2 := hF.1
    have hdn : ∀ᶠ x in 𝓝 t, e ≠ 0 ∧ I.root (A x) 2 ≠ 0 ∨ P.powDefined (e * I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl ⟨he, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have han : ∀ᶠ x in 𝓝 t, I.root (A x) 2 ≠ 0 ∨ P.powDefined (I.root (A x) 2) (-1) :=
      hA.mono fun _ hx => Or.inl (sqrt_ne_zero_of_mem_slitPlane hx)
    have hkn : ∀ᶠ x in 𝓝 t, (e ≠ 0 ∧ k ≠ 0) ∧ I.root (Y x) 2 ≠ 0 ∨
        P.powDefined (e * k * I.root (Y x) 2) (-1) :=
      hyN.mono fun _ hx => Or.inl ⟨⟨he, sqrt_ne_zero_of_mem_slitPlane hk⟩, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have hArc' : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (k * I.root (R x) 2 * (I.root (A x) 2)⁻¹) := by
      change ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (k * ComplexFunctions.sqrt (R x) * (ComplexFunctions.sqrt (A x))⁻¹)
      filter_upwards [hArc] with x hx
      change (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (k * ComplexFunctions.sqrt (R x) / ComplexFunctions.sqrt ((C : ℂ) * R x * S x)) at hx
      rw [← hAeq x] at hx
      simpa only [div_eq_mul_inv] using hx
    have hDom' : ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain
        (I.fn .arcsin (k * I.root (R x) 2 * (I.root (A x) 2)⁻¹)) 2⁻¹ := by
      change ∀ᶠ x in 𝓝 t, ComplexEllipticFDomain
        (ComplexFunctions.arcsin (k * ComplexFunctions.sqrt (R x) * (ComplexFunctions.sqrt (A x))⁻¹)) 2⁻¹
      filter_upwards [hDom] with x hx
      change ComplexEllipticFDomain
        (ComplexFunctions.arcsin (k * ComplexFunctions.sqrt (R x) / ComplexFunctions.sqrt ((C : ℂ) * R x * S x))) 2⁻¹ at hx
      rw [← hAeq x] at hx
      simpa only [div_eq_mul_inv] using hx
    have hDomE := hDom'.mono fun x hx => (show ComplexEllipticEDomain (I.fn .arcsin
      (k * I.root (R x) 2 * (I.root (A x) 2)⁻¹)) 2⁻¹ from hx.1)
    repeat' first | assumption | apply And.intro
  · have dP := (hasDerivAt_exterior_rational_negative_ratio_primitives hCp hq0 hyN.self_of_nhds
      (hAeq t ▸ hA.self_of_nhds)).2.div_const e
    refine (dP.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · change (Y t / (R t * ComplexFunctions.sqrt ((C : ℂ) * R t * S t))) / e =
        t ^ 2 * ((ComplexFunctions.sqrt (A t))⁻¹ * (d + e * t ^ 2)⁻¹)
      rw [← hAeq, hDeq]
      have hyval : Y t = -(e * d⁻¹) * t ^ 2 := by dsimp [Y]; rw [mul_pow, hq2]
      rw [hyval]
      change (-(e * d⁻¹) * t ^ 2) / (R t * ComplexFunctions.sqrt (A t)) / e =
        t ^ 2 * ((ComplexFunctions.sqrt (A t))⁻¹ * (-d * R t)⁻¹)
      generalize ComplexFunctions.sqrt (A t) = u, R t = v
      simp only [div_eq_mul_inv, mul_inv, neg_inv]
      field_simp [he]
    · dsimp only
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg]
      rw [hAeq x]
      generalize ComplexFunctions.sqrt (R x) = ur, ComplexFunctions.sqrt (Y x) = uy
      generalize ComplexFunctions.sqrt ((C : ℂ) * R x * S x) = ua
      generalize ComplexFunctions.sqrt (2 * (C : ℂ)) = k
      generalize ComplexFunctions.arcsin (k * ur * ua⁻¹) = z
      ring

private def exteriorNegativeRatioSample (s : String) : ℂ := if s = "a" ∨ s = "e" then -1 else 1

private theorem exterior_negative_ratio_sample_body {t : ℂ} (ht : -1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, -1 + x ^ 4 ∈ Complex.slitPlane ∧ 1 + -(x ^ 2) ≠ 0 := by
  have h := (show ContinuousAt (fun x : ℂ => -1 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)
  refine h.mono fun x hx => ⟨hx, fun hz => ?_⟩
  have h₂ : x ^ 2 = 1 := by linear_combination -hz
  apply Complex.slitPlane_ne_zero hx
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h₂]
  norm_num

/-- At `a = e = -1`, `c = d = 1`, `x = 2i`, the quartic radicand is 15 but a printed prefactor root has radicand −4. -/
theorem rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorNegativeRatioSample c := by
    norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorNegativeRatioSample "x" x) rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_negative_ratio_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, sub_eq_add_neg, neg_mul, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.2 E hE exteriorNegativeRatioSample hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorNegativeRatioSample c := by
    norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorNegativeRatioSample "x" x) rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_negative_ratio_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, sub_eq_add_neg, neg_mul, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE exteriorNegativeRatioSample (by constants_off_cuts [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample]) hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 2, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨exteriorNegativeRatioSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation]
  · have ht : -1 + (2 : ℂ) ^ 4 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]
    filter_upwards [exterior_negative_ratio_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, evalWithPowers,
      K.pow_two, complex_pow4, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, intValue?_neg_one_complex, hx.1, sub_eq_add_neg, neg_mul, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]

/-- At `a = e = -1`, `c = d = 1`, `x = 2i`, the quartic radicand is 15 but a printed prefactor root has radicand −4. -/
theorem rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorNegativeRatioSample c := by
    norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorNegativeRatioSample "x" x) rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_negative_ratio_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, sub_eq_add_neg, neg_mul, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.2 E hE exteriorNegativeRatioSample hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) exteriorNegativeRatioSample c := by
    norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : -1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update exteriorNegativeRatioSample "x" x) rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_negative_ratio_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hx.1, sub_eq_add_neg, neg_mul, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE exteriorNegativeRatioSample (by constants_off_cuts [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample]) hc t hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, complex_sqrt_one, h2, h4,
    Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 2, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨exteriorNegativeRatioSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation]
  · have ht : -1 + (2 : ℂ) ^ 4 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]
    filter_upwards [exterior_negative_ratio_sample_body ht] with x hx
    norm_num [rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorNegativeRatioSample, DefinedWithPowers, evalWithPowers,
      K.pow_two, complex_pow4, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, intValue?_neg_one_complex, hx.1, sub_eq_add_neg, neg_mul, hx.2, sqrt_ne_zero_of_mem_slitPlane hx.1]

end OSR.Rubi
