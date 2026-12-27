module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules010To053
public import OSR.Toolkit.EllipticSexticComplex
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

def sexticQuotientWeight : Expr :=
  .app2 .mul (.var "d") (.pow (.pow complexSexticK (.int 2)) (.int (-1)))

def sexticAlgebraicTerm : Expr :=
  .app2 .mul (.app2 .mul (.var "x") (.app2 .root complexSexticRadicand (.int 2)))
    (.pow (.app2 .mul (.var "a") complexSexticD) (.int (-1)))

def sexticEllipticTerm (name : String) : Expr :=
  .app2 .mul complexSexticG (.head ⟨"rubi1", name⟩ (.args [complexSexticPhi, complexSexticM]))

/-- The same complex sextic coordinate works for arbitrary constant and quartic weights. -/
def rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos : CalculusRule :=
  let e := sexticQuotientWeight
  let half := Expr.pow (.int 2) (.int (-1))
  { rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm with
    id := "integration.rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos"
    conditions := complexSexticConditions
    offCutComplex := [complexSexticW, complexSexticB]
    result := .app2 .add
      (.app2 .sub
        (.app2 .mul (.app2 .mul (.app2 .mul e (.app2 .add (.int 1) complexSexticRho)) half) sexticAlgebraicTerm)
        (.app2 .mul (.app2 .mul e complexSexticRho) (sexticEllipticTerm "EllipticE")))
      (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul e (.app2 .sub complexSexticRho (.int 1))) half))
        (sexticEllipticTerm "EllipticF")) }

def rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos.heads : List HeadSemantics := [ellipticF, ellipticE]

/-- Both the inverse cosine and the elliptic kernel are on their principal branches. -/
theorem rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos.heads
      rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    (by simp [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos.heads, AllHeadsHaveMeaning, ellipticF, ellipticE]) (fun E _ => complex_sextic_cuts_thin E _) fun E hE env hc t hF hC => ?_
  obtain ⟨ha, hb, hd, hkb⟩ := complex_sextic_conditions E hc
  have H := EllipticFHeadHasItsMeaning.complex (fun h hm m hv => hE h (by simp_all [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos.heads]) m hv)
  have J := EllipticEHeadHasItsMeaning.complex (fun h hm m hv => hE h (by simp_all [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos.heads]) m hv)
  have ev (u v : ℂ) : E.head ⟨"rubi1", "EllipticE"⟩ [u, v] = complexEllipticE u v := J.val u v
  have edom (u v : ℂ) : E.headDefined ⟨"rubi1", "EllipticE"⟩ [u, v] ↔ ComplexEllipticEDomain u v := J.dom u v
  have hv (u v : ℂ) : E.head ⟨"rubi1", "EllipticF"⟩ [u, v] = complexEllipticF u v := H.val u v
  have hdom (u v : ℂ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [u, v] ↔ ComplexEllipticFDomain u v := H.dom u v
  have K := PowerDerivativeLaws.complexWithHeads E
  have p6 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 6 = z ^ 6 := by simpa using K.pow_int z 6
  have p4 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 4 = z ^ 4 := by simpa using K.pow_int z 4
  generalize ha' : env "a" = a, hb' : env "b" = b, hc' : env "c" = c, hd' : env "d" = d at *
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
  simp only [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, complexSexticW, complexSexticB, complexSexticD, complexSexticU,
    complexSexticK, complexSexticRho, evalWithPowers, evalArgumentsWithPowers, K.pow_two, K.pow_neg_one,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    ha', hb', Int.cast_ofNat, Int.cast_one, Int.cast_neg, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, intValue?_two_complex, div_eq_mul_inv] at hC
  change ∀ᶠ x in 𝓝 t, W x ∈ Complex.slitPlane ∧ B x ∈ Complex.slitPlane at hC
  have h6 : intValue? (6 : ℂ) = some 6 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have h4 : intValue? (4 : ℂ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  simp [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, p6, ha', hb', FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, h6, intValue?_two_complex, intValue?_neg_one_complex] at hF
  have hf : ∀ᶠ x in 𝓝 t, a + b * x ^ 6 ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1, hF.2.2] with x h1 h2
    exact h1.resolve_right fun hz => K.ne_zero_of_ne_zero_or_powDefined_neg_one h2 (by simp [hz, ComplexFunctions.sqrt])
  let e := d * (k ^ 2)⁻¹
  have key (x : ℂ) (hWx : W x ∈ Complex.slitPlane) (hBx : B x ∈ Complex.slitPlane)
      (hfx : a + b * x ^ 6 ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_sextic_weighted_complex (c := c) (e := e) hρ hk ha hWx hBx ((hA x) ▸ hfx)
  constructor
  · filter_upwards [hC, hf] with x hx hfx
    have hDx : D x ≠ 0 := fun h => Complex.slitPlane_ne_zero hx.1 (by simp [W, h])
    have hw := sqrt_ne_zero_of_mem_slitPlane hx.1
    have hr := sqrt_ne_zero_of_mem_slitPlane hfx
    obtain ⟨hout, heout, _⟩ := key x hx.1 hx.2 hfx
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, sexticQuotientWeight, sexticAlgebraicTerm, sexticEllipticTerm, complexSexticG,
      complexSexticW, complexSexticB, complexSexticD, complexSexticU, complexSexticK, complexSexticRho,
      complexSexticPhi, complexSexticM, complexSexticRadicand, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, H.dom, J.dom, K.pow_neg_one, K.pow_two, p4, p6, ha', hb', hc', hd',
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
    have hD' : ¬D x = 0 := hDx
    simp only [D, W, B, k, ρ, div_eq_mul_inv] at hY' hD' hx hw
    refine ⟨⟨⟨Or.inl hk, Or.inl hfx, Or.inl ⟨ha, hD'⟩⟩, Or.inl hk,
      ⟨⟨Or.inl hD', Or.inl hx.2⟩, ⟨Or.inl hfx, ⟨Or.inl hD', Or.inl hx.1⟩⟩, Or.inl ⟨hr, hw⟩⟩,
      ⟨Or.inl hD', hY'⟩, (edom _ _).2 (by simpa only [φ, m, div_eq_mul_inv, one_mul] using heout)⟩,
      Or.inl hk, ⟨⟨Or.inl hD', Or.inl hx.2⟩, ⟨Or.inl hfx, ⟨Or.inl hD', Or.inl hx.1⟩⟩, Or.inl ⟨hr, hw⟩⟩,
      ⟨Or.inl hD', hY'⟩, (hdom _ _).2 (by simpa only [φ, m, div_eq_mul_inv, one_mul] using hout)⟩
  · have deriv := (key t hC.self_of_nhds.1 hC.self_of_nhds.2 hf.self_of_nhds).2.2
    simp only [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos, rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm,
      sexticQuotientWeight, sexticAlgebraicTerm, sexticEllipticTerm, complexSexticG, complexSexticW, complexSexticB, complexSexticD, complexSexticU, complexSexticK,
      complexSexticRho, complexSexticPhi, complexSexticM, complexSexticRadicand, evalWithPowers,
      evalArgumentsWithPowers, H.val, J.val, hv, ev, K.pow_neg_one, K.pow_two, p4, p6, ha', hb', hc', hd', Function.update_self,
      Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_two_complex]
    have he : e * (k * t ^ 2) ^ 2 = d * t ^ 4 := by
      dsimp only [e]
      field_simp [hk]
    simpa only [he, ← hA, div_eq_mul_inv] using deriv

/-- With `a = b = r = x = 1`, both cut radicands and the original radicand are positive. -/
theorem rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos_applies_complex :
    ∃ env, RuleAppliesAt (FieldInterpretation.complex.withHeadInterpretation sexticArccosSampleHead)
      rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos env 1 ∧
      ∀ e ∈ [complexSexticW, complexSexticB],
        eval (FieldInterpretation.complex.withHeadInterpretation sexticArccosSampleHead)
          (Function.update env "x" 1) e ∈ Complex.slitPlane := by
  have henv : Function.update (fun _ : String => (1 : ℂ)) "x" 1 = fun _ => 1 := by
    funext v; by_cases hv : v = "x" <;> simp [hv]
  refine ⟨fun _ => 1, ⟨?_, ?_⟩, henv.symm ▸ sexticArccosSampleHead_cuts⟩
  · have h3 : intValue? (3 : ℂ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos, complexSexticConditions,
      complexSexticK, Condition.Holds, Defined, DefinedArguments, eval, evalArguments,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, sexticArccosSampleHead, h3]
  · have h4 : intValue? (4 : ℂ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    have h6 : intValue? (6 : ℂ) = some 6 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    have h : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ 6 ∈ Complex.slitPlane :=
      (show Continuous (fun x : ℂ => 1 + x ^ 6) by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [h] with x hx
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormComplexArccos,
      rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, Defined, eval, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, h4, h6, intValue?_two_complex, intValue?_neg_one_complex,
      hx, sqrt_ne_zero_of_mem_slitPlane hx]

end OSR.Rubi
