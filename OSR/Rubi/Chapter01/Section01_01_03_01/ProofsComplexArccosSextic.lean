module

public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules014To055AndUnreleasedRule065AndVersion4_16Rules050To051
public import OSR.Toolkit.EllipticSexticComplex
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.SymDeriv
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

/-- Use any cubic root `r` of `b/a` and the two cut radicands of the arccos coordinate. -/
def rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos : CalculusRule :=
  { rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm with
    id := "integration.rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos"
    conditions := complexSexticConditions
    offCutComplex := [complexSexticW, complexSexticB]
    result := .app2 .mul complexSexticG (.head ⟨"rubi1", "EllipticF"⟩ (.args [complexSexticPhi, complexSexticM])) }

def rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos.heads : List HeadSemantics := [ellipticF]

/-- Both the inverse cosine and the elliptic kernel are on their principal branches. -/
theorem rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos.heads
      rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => complex_sextic_cuts_thin E _) fun E hE env hc t hF hC => ?_
  obtain ⟨ha, hb, hd, hkb⟩ := complex_sextic_conditions E hc
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv (u v : ℂ) : E.head ⟨"rubi1", "EllipticF"⟩ [u, v] = complexEllipticF u v := H.val u v
  have hdom (u v : ℂ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [u, v] ↔ ComplexEllipticFDomain u v := H.dom u v
  have K := PowerDerivativeLaws.complexWithHeads E
  have p6 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 6 = z ^ 6 := by simpa using K.pow_int z 6
  generalize ha' : env "a" = a, hb' : env "b" = b at *
  let k := E.fn "r" [b, a]
  let ρ := ComplexFunctions.sqrt (3 : ℂ)
  have hρ : ρ ^ 2 = 3 := SymbolicDerivative.FnC.sqrt_sq _
  have hrho : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  change a * k ^ 3 = b at hkb
  have hk : k ≠ 0 := fun h => hb (by rw [← hkb, h]; ring)
  let D := fun x : ℂ => 1 + (1 + ρ) * (k * x ^ 2)
  let W := fun x : ℂ => 4 * ρ * (k * x ^ 2) * (1 + k * x ^ 2) / D x ^ 2
  let B := fun x : ℂ => (1 - k * x ^ 2 + (k * x ^ 2) ^ 2) / D x ^ 2
  let φ := fun x : ℂ => ComplexFunctions.arccos ((1 + (1 - ρ) * (k * x ^ 2)) / D x)
  let m := (2 + ρ) / 4
  have hA (x : ℂ) : a + b * x ^ 6 = a * (1 + (k * x ^ 2) ^ 3) := by rw [← hkb]; ring
  simp only [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, complexSexticW, complexSexticB, complexSexticD, complexSexticU,
    complexSexticK, complexSexticRho, evalWithPowers, evalArgumentsWithPowers, K.pow_two, K.pow_neg_one,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    ha', hb', Int.cast_ofNat, Int.cast_one, Int.cast_neg, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, intValue?_two_complex, div_eq_mul_inv] at hC
  change ∀ᶠ x in 𝓝 t, W x ∈ Complex.slitPlane ∧ B x ∈ Complex.slitPlane at hC
  have h6 : intValue? (6 : ℂ) = some 6 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have h4 : intValue? (4 : ℂ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  simp [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, p6, ha', hb', FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, h6, intValue?_two_complex, intValue?_neg_one_complex] at hF
  have hf : ∀ᶠ x in 𝓝 t, a + b * x ^ 6 ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x h1 h2
    exact h1.resolve_right fun hz => K.ne_zero_of_ne_zero_or_powDefined_neg_one h2 (by simp [hz, ComplexFunctions.sqrt])
  have key (x : ℂ) (hWx : W x ∈ Complex.slitPlane) (hBx : B x ∈ Complex.slitPlane)
      (hfx : a + b * x ^ 6 ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_sextic_arccos_complex hρ hk ha hWx hBx ((hA x) ▸ hfx)
  constructor
  · filter_upwards [hC, hf] with x hx hfx
    have hDx : D x ≠ 0 := fun h => Complex.slitPlane_ne_zero hx.1 (by simp [W, h])
    have hw := sqrt_ne_zero_of_mem_slitPlane hx.1
    have hr := sqrt_ne_zero_of_mem_slitPlane hfx
    have hout := (key x hx.1 hx.2 hfx).1
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, complexSexticG,
      complexSexticW, complexSexticB, complexSexticD, complexSexticU, complexSexticK, complexSexticRho,
      complexSexticPhi, complexSexticM, complexSexticRadicand, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, H.dom, K.pow_neg_one, K.pow_two, p6, ha', hb',
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, h4, h6, intValue?_two_complex,
      intValue?_neg_one_complex, hrho, hd]
    have hY : 1 - ((1 + (1 - ρ) * (k * x ^ 2)) / D x) ^ 2 = W x := by
      dsimp only [W]
      rw [div_pow]
      field_simp [hDx]
      dsimp only [D]; ring
    have hY' := hY ▸ hx.1
    have hD' : ¬D x = 0 := hDx
    simp only [D, W, B, k, ρ, div_eq_mul_inv] at hY' hD' hx hw
    exact ⟨⟨⟨Or.inl hD', Or.inl hx.2⟩,
      ⟨Or.inl hfx, ⟨Or.inl hD', Or.inl hx.1⟩⟩, Or.inl ⟨hr, hw⟩⟩,
      ⟨Or.inl hD', hY'⟩, (hdom _ _).2 (by simpa only [φ, m, div_eq_mul_inv, one_mul] using hout)⟩
  · have deriv := (key t hC.self_of_nhds.1 hC.self_of_nhds.2 hf.self_of_nhds).2.2.1
    simp only [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm,
      complexSexticG, complexSexticW, complexSexticB, complexSexticD, complexSexticU, complexSexticK,
      complexSexticRho, complexSexticPhi, complexSexticM, complexSexticRadicand, evalWithPowers,
      evalArgumentsWithPowers, H.val, hv, K.pow_neg_one, K.pow_two, p6, ha', hb', Function.update_self,
      Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_two_complex]
    simpa only [← hA, div_eq_mul_inv] using deriv

def sexticArccosSampleHead : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

theorem sexticArccosSample_cuts :
    ∀ e ∈ [complexSexticW, complexSexticB], eval (FieldInterpretation.complex.withHeadInterpretation sexticArccosSampleHead)
      (fun _ => 1) e ∈ Complex.slitPlane := by
  have h3 : 0 < √(3 : ℝ) := by positivity
  have hD : 0 < 2 + √(3 : ℝ) := by positivity
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · norm_num [complexSexticW, complexSexticU, complexSexticD, complexSexticRho, complexSexticK, eval,
      evalArguments, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_two_complex, intValue?_neg_one_complex, sexticArccosSampleHead, complex_sqrt_three]
    norm_cast
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  · norm_num [complexSexticB, complexSexticU, complexSexticD, complexSexticRho, complexSexticK, eval,
      evalArguments, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_two_complex, intValue?_neg_one_complex, sexticArccosSampleHead, complex_sqrt_three]
    norm_cast
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)

/-- With `a = b = r = x = 1`, both cut radicands and the original radicand are positive. -/
theorem rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos_applies_complex :
    ∃ env, RuleAppliesAt (FieldInterpretation.complex.withHeadInterpretation sexticArccosSampleHead)
      rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos env 1 ∧
      ∀ e ∈ [complexSexticW, complexSexticB],
        eval (FieldInterpretation.complex.withHeadInterpretation sexticArccosSampleHead)
          (Function.update env "x" 1) e ∈ Complex.slitPlane := by
  have henv : Function.update (fun _ : String => (1 : ℂ)) "x" 1 = fun _ => 1 := by
    funext v; by_cases hv : v = "x" <;> simp [hv]
  refine ⟨fun _ => 1, ⟨?_, ?_⟩, henv.symm ▸ sexticArccosSample_cuts⟩
  · have h3 : intValue? (3 : ℂ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos, complexSexticConditions,
      complexSexticK, Condition.Holds, Defined, DefinedArguments, eval, evalArguments,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, sexticArccosSampleHead, h3]
  · have h6 : intValue? (6 : ℂ) = some 6 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    have h : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ 6 ∈ Complex.slitPlane :=
      (show Continuous (fun x : ℂ => 1 + x ^ 6) by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [h] with x hx
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormComplexArccos,
      rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, Defined, eval, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, h6, intValue?_two_complex, intValue?_neg_one_complex,
      hx, sqrt_ne_zero_of_mem_slitPlane hx]

end OSR.Rubi
