module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section
noncomputable section

/-! # Quadratic square-root primitives with complex slopes -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem inverse_root_chart {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : EllipticRadicandLaws I P)
    {a b c s t : 𝕜} {f : UnaryOperation} (ha : I.lt 0 a) (hc : I.rootDefined c 2)
    (hr : I.root c 2 ≠ 0) (hb : b = s * c)
    (hD : ∀ w, I.rootDefined (1 + s * w ^ 2) 2 → 1 + s * w ^ 2 ≠ 0 → I.fnDefined f w)
    (hd : ∀ w, I.fnDefined f w → 1 + s * w ^ 2 ≠ 0 →
      HasDerivAt (I.fn f) (I.root (1 + s * w ^ 2) 2)⁻¹ w)
    (hF : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v ^ 2) 2 ∧ I.root (a + b * v ^ 2) 2 ≠ 0) :
    (∀ᶠ v in 𝓝 t, I.fnDefined f (I.root c 2 * v * (I.root a 2)⁻¹)) ∧
      HasDerivAt (fun v => I.fn f (I.root c 2 * v * (I.root a 2)⁻¹) * (I.root c 2)⁻¹)
        (I.root (a + b * t ^ 2) 2)⁻¹ t := by
  obtain ⟨da, a0⟩ := R.pos _ ha
  have ra := R.root_ne_zero da a0
  have e (v : 𝕜) : a + b * v ^ 2 = a * (1 + s * (I.root c 2 * v * (I.root a 2)⁻¹) ^ 2) := by
    field_simp
    rw [R.sq _ da, R.sq _ hc, hb]
    ring
  have h := hF.mono fun v hv => by
    rw [e] at hv
    obtain ⟨dom, scale⟩ := R.mul _ _ ha hv.1
    have nz : 1 + s * (I.root c 2 * v * (I.root a 2)⁻¹) ^ 2 ≠ 0 := by
      intro hz
      apply hv.2
      have hsq := (R.sq _ hv.1).trans (by rw [hz, mul_zero])
      by_contra hroot
      exact pow_ne_zero 2 hroot hsq
    exact And.intro (hD _ dom nz) (And.intro nz scale)
  obtain ⟨hv, hz, hscale⟩ := h.self_of_nhds
  have hl := ((hasDerivAt_id' t).const_mul (I.root c 2)).mul_const (I.root a 2)⁻¹
  refine ⟨h.mono fun _ hw => hw.1, (((hd _ hv hz).comp t hl).mul_const _).congr_deriv ?_⟩
  rw [e, hscale]
  field_simp [R.root_ne_zero (R.mul _ _ ha ((e t) ▸ hF.self_of_nhds.1)).1 hz]

def rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot : CalculusRule := { rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:19"
  conditions := [.gt (.var "a") (.int 0), .ne (.app2 .root (.var "b") (.int 2)) (.int 0)] }

noncomputable def rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot_holds_off_all_cuts :
    rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads .complex := by
  refine ⟨by simp [rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let R := EllipticRadicandLaws.complex E
  let A := InverseFunctionDerivativeLaws.complex
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.complexWithHeads E
  have he (z : ℂ) : (z ≠ 0 ∨ P.powDefined z (-1)) ↔ z ≠ 0 :=
    ⟨K.ne_zero_of_ne_zero_or_powDefined_neg_one, Or.inl⟩
  change AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.conditions rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.body rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.result
  intro env hcs t hF
  simp [rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot, rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one,
    K.pow_two, (InterpretationLaws.complexWithHeads E).pow_neg_one_defined, -eventually_and] at hcs hF ⊢
  simp [K.pow_two, K.pow_neg_one, he] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hc⟩ := hcs
  have h := inverse_root_chart R (b := b) (s := (1 : ℂ)) (c := b) (f := .arcsinh)
    ha hc.1 hc.2 (by simp) ?_ ?_ (hF.1.and hF.2)
  · have ha' := R.pos _ ha
    exact ⟨⟨⟨⟨hc.1, ha'.1, R.root_ne_zero ha'.1 ha'.2⟩, h.1⟩, hc⟩, h.2⟩
  · intro u h hn
    have h' := mem_slitPlane_of_rootDefined (E := E) h hn
    change u ^ 2 + 1 ∈ Complex.slitPlane
    simpa [add_comm, one_mul] using h'
  · intro u h hn
    simpa [FieldInterpretation.withHeadInterpretation, add_comm, one_mul] using A.arcsinh u h

open OSR.Calculus in
/-- `rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.withConstantsOffCut with id := "integration.rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut" }

/-- The heads of `rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut`. -/
noncomputable def rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads]) rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot_holds_off_all_cuts

example :
    let env : String → ℂ := fun k => if k = "a" then 1 else if k = "b" then 1 + Complex.I else 0
    AllConditionsHold .complex .complex env rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.body := by
  norm_num [rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot, rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, intValue?_eq_some_iff]
  intro h
  have hIm := congrArg Complex.im h
  simp at hIm

def rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot : CalculusRule := { rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:20"
  conditions := [.gt (.var "a") (.int 0), .ne (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2)) (.int 0)] }

noncomputable def rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot_holds_off_all_cuts :
    rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads .complex := by
  refine ⟨by simp [rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let R := EllipticRadicandLaws.complex E
  let A := InverseFunctionDerivativeLaws.complex
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.complexWithHeads E
  have he (z : ℂ) : (z ≠ 0 ∨ P.powDefined z (-1)) ↔ z ≠ 0 :=
    ⟨K.ne_zero_of_ne_zero_or_powDefined_neg_one, Or.inl⟩
  change AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.conditions rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.body rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.result
  intro env hcs t hF
  simp [rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot, rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one,
    K.pow_two, (InterpretationLaws.complexWithHeads E).pow_neg_one_defined, -eventually_and] at hcs hF ⊢
  simp [K.pow_two, K.pow_neg_one, he] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hc⟩ := hcs
  have h := inverse_root_chart R (b := b) (s := (-1 : ℂ)) (c := (-b)) (f := .arcsin)
    ha hc.1 hc.2 (by ring) ?_ ?_ (hF.1.and hF.2)
  · have ha' := R.pos _ ha
    exact ⟨⟨⟨⟨hc.1, ha'.1, R.root_ne_zero ha'.1 ha'.2⟩, h.1⟩, hc⟩, h.2⟩
  · intro u h hn
    change 1 - u ^ 2 ∈ Complex.slitPlane
    simpa [sub_eq_add_neg] using mem_slitPlane_of_rootDefined (E := E) h hn
  · intro u h hn
    simpa [FieldInterpretation.withHeadInterpretation, ← sub_eq_add_neg, neg_one_mul] using A.arcsin u h (by simpa [sub_eq_add_neg] using hn)

open OSR.Calculus in
/-- `rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.withConstantsOffCut with id := "integration.rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut" }

/-- The heads of `rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut`. -/
noncomputable def rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRootWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.heads]) rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot_holds_off_all_cuts

example :
    let env : String → ℂ := fun k => if k = "a" then 1 else if k = "b" then -1 + Complex.I else 0
    AllConditionsHold .complex .complex env rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot.body := by
  norm_num [rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedFormWithDefinedSlopeRoot, rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, intValue?_eq_some_iff]
  intro h
  have hIm := congrArg Complex.im h
  simp at hIm

end OSR.Rubi
