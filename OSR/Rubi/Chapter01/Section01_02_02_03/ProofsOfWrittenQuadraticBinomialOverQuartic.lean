module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Toolkit.PrincipalConstantRootFromWrittenSource
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues

@[expose] public section

/-! # Written quartic expansion with no added leading-coefficient test -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace WrittenQuadraticBinomialOverQuartic

abbrev parent := rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion
abbrev a := Expr.var "a"
abbrev c := Expr.var "c"
abbrev d := Expr.var "d"
abbrev e := Expr.var "e"
abbrev x := Expr.var "x"
abbrev proportional := Condition.eq
  (.app2 .add (.app2 .mul c (.pow d (.int 2)))
    (.app2 .mul (.app2 .mul (.int (-1)) a) (.pow e (.int 2)))) (.int 0)
abbrev de := Expr.app2 BinaryOperation.mul d e
abbrev radicand := Expr.app2 BinaryOperation.mul (.app2 .mul (.int 2) d) (.pow e (.int (-1)))
abbrev rootTest := Condition.defined (.app2 .root radicand (.int 2))
abbrev leadingTest := Condition.ne c (.int 0)
abbrev tests := [proportional, Condition.gt de (.int 0)]
abbrev quartic := Expr.app2 BinaryOperation.add a (.app2 .mul c (.pow x (.int 4)))

private theorem eq_read (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : principalCondition E env proportional) : env "c"*(env "d")^2-env "a"*(env "e")^2 = 0 := by
  simpa [proportional, a, c, d, e, evalWithPowers, neg_mul, sub_eq_add_neg,
    (PowerDerivativeLaws.complexWithHeads E).pow_two] using h.2.2

private theorem quartic_nonzero (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (hF : ∀ᶠ u in 𝓝 t, principalValue E parent.varyingVariables (Function.update env "x" u) parent.body) :
    env "a"+env "c"*t^4 ≠ 0 := by
  have hv : principalValue E parent.varyingVariables (Function.update env "x" t)
      (.pow quartic (.int (-1))) := hF.self_of_nhds.2
  have hn := principal_inverse_base_ne E hv
  simpa [quartic, a, c, x, evalWithPowers, principalP, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat] using hn

private theorem slope_of_written (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ∀ p ∈ tests, principalCondition E env p) : env "e" ≠ 0 := by
  have hp := (hc (.gt de (.int 0)) (by simp [tests])).2.2.2.2
  have hp' : 0 < (env "d"*env "e").re := by
    simpa [de, d, e, evalWithPowers, principalI, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex] using hp
  exact (nonzero_factors_of_pos_product hp').2

/-- The printed constant root needs a nonzero slope. The separate old
leading coefficient test is inherited from the source, not assumed. -/
theorem old_tests_from_source (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (heq : principalCondition E env proportional) (he : env "e" ≠ 0)
    (hF : ∀ᶠ u in 𝓝 t, principalValue E parent.varyingVariables (Function.update env "x" u) parent.body) :
    ∀ s ∈ parent.conditions, principalCondition E env s := by
  have hc := leading_ne_of_proportional_binomial he (eq_read E env heq) (quartic_nonzero E env t hF)
  have hroot : principalCondition E env rootTest :=
    constant_square_root_hasValue E ⟨⟨trivial, trivial⟩, parameter_inverse_hasValue E env he⟩
  intro s hs
  change s ∈ [proportional, leadingTest, rootTest] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact heq
  · exact ⟨trivial, trivial, by simpa [c, evalWithPowers, principalI,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using hc⟩
  · exact hroot

/-- The original result uses only the proportionality and the nonzero slope
on a regular source; the positive-product selector happens to imply it. -/
theorem holds_of_nonzero_slope :
    ({parent with conditions := [proportional, .ne e (.int 0)]}).HoldsForAllExponentsWithHeads rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.heads .complex := by
  apply principal_reduction_conditions_from_source rfl rfl rfl ?_
    rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_complex
  intro E env t hc hF
  exact old_tests_from_source E env t (hc proportional (by simp))
    (by simpa [e, evalWithPowers, principalI, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex] using (hc (.ne e (.int 0)) (by simp)).2.2) hF

end WrittenQuadraticBinomialOverQuartic

open WrittenQuadraticBinomialOverQuartic

/-- The 4.17.3.0 formula with the written tests, which do not explicitly
include `c ≠ 0` or the definedness of the principal square root. -/
def rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted : CalculusRule :=
  { parent with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:61"
    id := parent.id ++ "AsPrinted"
    conditions := tests }

noncomputable def rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.heads

/-- The zero-leading case yields an identically zero source denominator, not
a missing chart on a regular source. No original expression is changed. -/
theorem rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted.heads .complex := by
  have h := principal_reduction_conditions_from_source (r := parent) (cs := tests) rfl rfl rfl
    (fun E env t hc hF => old_tests_from_source E env t (hc proportional (by simp [tests]))
      (slope_of_written E env hc) hF)
    rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_complex
  exact h

noncomputable abbrev binomialQuarticSample : String → ℂ := fun _ => 1

/-- A nonvacuous written source: `(1+x²)/(1+x⁴)` near `1`. -/
theorem quadratic_binomial_over_quartic_written_source :
    (CoverageReading.complex HeadInterpretation.none).SourceAt
      rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted binomialQuarticSample 1 := by
  constructor
  · norm_num [CoverageReading.complex, rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted,
      tests, proportional, de, a, c, d, e, binomialQuarticSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      evalWithPowers, PrincipalDomain.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff]
  · have hn : ∀ᶠ t : ℂ in 𝓝 1, 1+t^4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun t : ℂ => 1+t^4) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
    filter_upwards [hn] with t ht
    have h0 := Complex.slitPlane_ne_zero ht
    norm_num [CoverageReading.complex, rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansionAsPrinted,
      parent, rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion, binomialQuarticSample,
      HasValueOffCuts, evalWithPowers, Expr.closed, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      Function.update, intValue?_eq_some_iff, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, ht, h0]

end OSR.Rubi
