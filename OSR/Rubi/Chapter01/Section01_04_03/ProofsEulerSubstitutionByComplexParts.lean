module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerSubstitutionByFoldParts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EulerComplexParts

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev eulerComplexPartsConditions : List Condition :=
  [.eq foldDisc (.int 0), .ne (foldV "c") (.int 0), eulerFoldBalance, .ne (foldV "e") (.int 0)]

/-- Use the same parts residual on either complex square-root chart;
the repeated root has no neighborhood in the written complex source. -/
def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut : CalculusRule :=
  let parts := rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts
  { rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted with
    id := "integration.rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut"
    shape := .antiderivSubst
    x := "x"
    conditions := eulerComplexPartsConditions
    result := parts.result
    integrals := parts.integrals
    substs := parts.substs }

local notation "complexFoldParts" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut
local notation "EulerEC(" E ")" => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
private abbrev EulerComplexDefined (E : HeadInterpretation ℂ) := HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex ["x", "I1"]

private theorem euler_fold_parts_complex (E : HeadInterpretation ℂ) :
    (complexFoldParts).HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (EulerComplexDefined E) (ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex) (complexFoldParts).body := by
  simp only [CalculusRule.HoldsOnDomain, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts]
  change ∀ env, _ → ∀ t, (∀ᶠ v in 𝓝 t, (EulerComplexDefined E) (Function.update env "x" v) (complexFoldParts).body) → _
  intro env hcs t hF
  let a := env "a"; let b := env "b"; let c := env "c"
  let d := env "d"; let e := env "e"; let f := env "f"
  let z := -b / (2*c)
  let u := d + e*z
  let Y (x : ℂ) := d + e*x + f * ComplexFunctions.sqrt (a + b*x + c*x^2)
  let P := PowerExtension.complexWithHeads E
  let B (x : ℂ) := env "g" + env "h" * P.pow x (env "n")
  let F (x : ℂ) := P.pow (B x) (env "p")
  let F' (x : ℂ) := env "p" * P.pow (B x) (env "p"-1) * (env "h" * (env "n" * P.pow x (env "n"-1)))
  let FD (x : ℂ) := P.powDefined x (env "n") ∧ P.powDefined (B x) (env "p")
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : c ≠ 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, c] using
      (hcs (.ne (foldV "c") (.int 0)) (by simp [eulerComplexPartsConditions])).2.2
  have hD : b^2 - 4*a*c = 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, a, b, c, Complex.cpow_natCast] using
      (hcs (.eq foldDisc (.int 0)) (by simp [eulerComplexPartsConditions])).2.2
  have he : e ≠ 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, e] using
      (hcs (.ne (foldV "e") (.int 0)) (by simp [eulerComplexPartsConditions])).2.2
  have hb : e^2 = c*f^2 := by
    simpa [eulerFoldBalance, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, c, e, f, Complex.cpow_natCast] using
      (hcs eulerFoldBalance (by simp [eulerComplexPartsConditions])).2.2
  have hS (x : ℂ) (hx : (EulerComplexDefined E) (Function.update env "x" x) (complexFoldParts).body) :
      (a+b*x+c*x^2 ∈ Complex.slitPlane ∨ a+b*x+c*x^2 = 0) ∧ FD (Y x) := by
    simp [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
      FD, B, P, Y, a, b, c, d, e, f, HasValueOffCuts, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, Function.update,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      intValue?_eq_some_iff, Complex.cpow_natCast] at hx ⊢
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hCut := repeated_quadratic_slit_of_eventually hc hD (hF.mono fun x hx => (hS x hx).1)
  have hFD := (hS t hF.self_of_nhds).2
  have hOpen : ∀ᶠ w in 𝓝 (Y t), FD w := by
    have hB : ContinuousAt B (Y t) := (((K.deriv _ _ hFD.1).continuousAt).const_mul _).const_add _
    exact (K.defined_nhds _ _ hFD.1).and (hB.eventually (K.defined_nhds _ _ hFD.2))
  have hSub (x : ℂ) : substitutedValueAtWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env [("I1", eulerFoldY)] "x" "I1" x = Y x := by
    simp [substitutedValueAtWithPowers, eulerFoldY, eulerFoldSqrt, evalWithPowers, Function.update,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Y, a, b, c, d, e, f, Complex.cpow_natCast]
  have hBody (x : ℂ) : EulerEC(E) (Function.update env "x" x) (complexFoldParts).body = F (Y x) := by
    simp [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
      F, B, P, Y, a, b, c, d, e, f, evalWithPowers, Function.update, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_natCast]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    refine ⟨hF.mono fun x hx w hw => ?_, ?_⟩
    · have hw' : w = eulerFoldY := Option.some.inj hw.symm
      rw [hw']
      have hcut := (hS x hx).1
      simp [eulerFoldY, eulerFoldSqrt, HasValueOffCuts, evalWithPowers, Function.update,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
        Expr.variesWith, Expr.varList, Expr.closed, intValue?_eq_some_iff, Complex.cpow_natCast,
        a, b, c] at hcut ⊢
      exact hcut
    · change ∀ᶠ w in 𝓝 (substitutedValueAtWithPowers _ _ env [("I1", eulerFoldY)] "x" "I1" t), _
      rw [hSub]
      filter_upwards [hOpen] with w hw
      have hn := K.defined_sub_one hw.1
      have hp := K.defined_sub_one hw.2
      simp [eulerFoldResidual, eulerFoldBase, HasValueOffCuts, evalWithPowers, Function.update,
        Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, B, P, z, b, c, hc] at hn hp ⊢
      exact ⟨⟨hw.1, hp⟩, hn⟩
  · intro Φ hΦ
    have hJ := hΦ ("I1", eulerFoldResidual) (List.mem_singleton_self _)
    simp only [Prod.fst, Prod.snd, hSub] at hJ
    have hJ' : HasDerivAt (Φ "I1") ((Y t-u) * F' (Y t)) (Y t) := by
      simpa [eulerFoldResidual, eulerFoldBase, F', B, P, u, d, e, z, b, c,
        evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using hJ
    have hdF : HasDerivAt F (F' (Y t)) (Y t) := K.hasDerivAt_binomial_pow_sub_one hFD.1 hFD.2
    obtain ⟨s, hd, hy, hs⟩ := hasDerivAt_euler_repeated_complex (d := d) hc hD hb hCut
    have h := hasDerivAt_euler_complex_parts he hd hy hs hdF hJ'
    refine ⟨hF.mono fun x hx => ?_, ?_⟩
    · simp [HasValueOffCuts, evalWithPowers, Function.update,
        assignmentWithSubstitutedIntegralValuesWithPowers, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
        hc, he, c, e] at hx ⊢
      simpa [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, HasValueOffCuts,
        evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using hx
    · refine (h.congr_deriv (hBody t).symm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp [foldS, foldM, foldD, foldV, foldCenter, z, b, c, e, Function.update, F, B, P, Y,
        a, d, f, assignmentWithSubstitutedIntegralValuesWithPowers, evalWithPowers, one_div,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.cpow_natCast,
        PowerExtension.complexWithHeads, substitutedValueAtWithPowers, eulerFoldY, eulerFoldSqrt,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution]

def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut.heads : List HeadSemantics := []

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut_holds_complex :
    (complexFoldParts).HoldsForAllExponentsWithHeads rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut.heads],
    fun E _ => ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim, euler_fold_parts_complex E⟩⟩

end OSR.Rubi
