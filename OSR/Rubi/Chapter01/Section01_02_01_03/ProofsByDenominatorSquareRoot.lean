module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsOfTrinomialReductionsAtProportionalLinears
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Absorb the denominator root in the Jacobian

The coordinate `y = √(f + g x)` is nonconstant wherever the source is
regular. Its inverse pulls back the two other radicals unchanged. The
Jacobian cancels the denominator affine radical without a determinant
or a radical of a parameter expression.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace DenominatorSquareRoot

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (r : Expr) := r.pow (z (-1))
abbrev sqrt (r : Expr) := Expr.app2 .root r (z 2)
abbrev affine (a b : String) (X : Expr) := add (v a) (mul (v b) X)
abbrev quad (X : Expr) := add (affine "a" "b" X) (mul (v "c") (X.pow (z 2)))
abbrev coordinate := sqrt (affine "f" "g" (v "x"))
abbrev inverseCoordinate := mul (add ((v "x").pow (z 2)) (mul (z (-1)) (v "f"))) (inv (v "g"))
abbrev pullbackIntegrand := mul (sqrt (affine "d" "e" inverseCoordinate)) (inv (sqrt (quad inverseCoordinate)))

end DenominatorSquareRoot
open DenominatorSquareRoot

/-- The denominator radical is a coordinate on the original source domain. -/
def rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot : CalculusRule :=
  { rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted with
    id := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.id ++ "ByDenominatorSquareRoot"
    shape := .antiderivSubst
    conditions := [.ne (v "g") (z 0)]
    result := mul (mul (z 2) (inv (v "g"))) (v "I1")
    integrals := [("I1", pullbackIntegrand)]
    substs := [("I1", coordinate)]
    offCutReal := [], offCutComplex := [], excluded := [] }

private theorem denominator_root_sound {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot.conditions rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot.body
      rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot.result rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot.integrals rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t hF => ?_
  simp only [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, pullbackIntegrand, coordinate, inverseCoordinate,
    affine, quad, inv, sqrt, mul, add, z, v] at hc hF ⊢
  read_rule at hc hF
  let A (u : 𝕜) := env "f" + env "g" * u
  let R (u : 𝕜) := I.root (A u) 2
  have hg : env "g" ≠ 0 := by simpa using hc
  have hRoots := L.eventually_hasStrictDerivAt_root_comp (u := A) (u' := fun _ => env "g")
    (hF.mono fun u hu => ⟨by simpa [A] using ((hasStrictDerivAt_id u).const_mul (env "g")).const_add (env "f"),
      hu.2.1.1, fun hz => left_ne_zero_of_mul hu.2.2 (by
        change I.root (A u) 2 = 0
        exact (pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hu.2.1.1).trans hz))⟩)
  refine ⟨2 * (env "g")⁻¹, fun u => env "g" * (2 * R u)⁻¹, ?_⟩
  filter_upwards [hF, hRoots] with u hu ⟨hR, hSq, hD⟩
  have hInv : (R u ^ 2 + -1 * env "f") * (env "g")⁻¹ = u := by
    change (I.root (A u) 2 ^ 2 + _) * _ = _
    rw [hSq]
    dsimp [A]
    field_simp
    ring
  read_rule
  change _ ∧ _ ∧ _ ∧ _
  simp only [← show R u = I.root (env "f" + env "g" * u) 2 from rfl, hInv, hg, not_false_eq_true, true_and, and_true]
  refine ⟨⟨hu.2.1.1, hD, mul_ne_zero hg (inv_ne_zero (mul_ne_zero two_ne_zero hR))⟩,
    ⟨hu.1, hu.2.1.2, right_ne_zero_of_mul hu.2.2⟩, ?_⟩
  field_simp [hg, hR, right_ne_zero_of_mul hu.2.2]

theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot_holds_real : rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (denominator_root_sound InterpretationLaws.real)

theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot_holds_complex : rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (denominator_root_sound InterpretationLaws.complex)

/-- The slope condition follows from the written selectors. -/
theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted.heads [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted.heads
    ellipticPi_allHeadsHaveMeaning_complex
  let env : String → ℂ := fun _ => 1
  refine ⟨by simp, ?_, ⟨E, env, 0, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · norm_num [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, CoverageReading.complex, ConditionHoldsWithPrincipalValues, env,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · have hL : ∀ᶠ x : ℂ in 𝓝 0, 1+x ∈ Complex.slitPlane := (show ContinuousAt (fun x : ℂ => 1+x) 0 by fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hQ : ∀ᶠ x : ℂ in 𝓝 0, 1+x+x^2 ∈ Complex.slitPlane := (show ContinuousAt (fun x : ℂ => 1+x+x^2) 0 by fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hL, hQ] with x hL hQ
    norm_num [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, CoverageReading.complex, env, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Function.update, Expr.variesWith, Expr.varList,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
      intValue?_eq_some_iff, Complex.cpow_natCast, complex_sqrt_eq_zero,
      hL, hQ, Complex.slitPlane_ne_zero hL, Complex.slitPlane_ne_zero hQ]
  · intro E _ env t ht
    refine ⟨rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot, by simp, ?_, ?_⟩
    · intro c hc
      have h : c = .ne (v "g") (z 0) := by simpa [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot] using hc
      subst c
      exact ht.1 _ (by simp [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, v, z])
    · filter_upwards [ht.2] with u hu
      simpa [CoverageReading.complex, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormByDenominatorSquareRoot,
        rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, undefinedAtZerosOf, undefinedOnBranchCutsOf,
        HasValueOffCuts, Expr.variesWith, Expr.varList] using hu

end OSR.Rubi
