module

public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.PrincipalConstantRootFromWrittenSource
public import OSR.Toolkit.VariantCoverage
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues

@[expose] public section

/-! # The written quartic split already defines its constant radicand -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace WrittenXSquaredOverQuartic

abbrev parent := rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion
abbrev a := Expr.var "a"
abbrev b := Expr.var "b"
abbrev c := Expr.var "c"
abbrev disc := Expr.app2 BinaryOperation.add (.pow b (.int 2))
  (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) a) c)
abbrev ac := Expr.app2 BinaryOperation.mul a c
abbrev ratio := Expr.app2 BinaryOperation.mul a (.pow c (.int (-1)))
abbrev rootTest := Condition.defined (.app2 .root ratio (.int 2))
abbrev tests := [Condition.gt (.int 0) disc, Condition.gt ac (.int 0)]

/-- Only the reciprocal of `c`, not the principal square-root operator,
needs definedness from the parameter tests. -/
theorem root_test_of_nonzero (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : env "c" ≠ 0) : PrincipalCondition E env rootTest :=
  constant_square_root_hasValue E ⟨trivial, parameter_inverse_hasValue E env hc⟩

/-- The written positive product is stronger than the nonzero scale needed
by the printed residuals. -/
theorem scale_nonzero_of_written (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ∀ s ∈ tests, PrincipalCondition E env s) : env "c" ≠ 0 := by
  have hp := (hc (.gt ac (.int 0)) (by simp [tests])).2.2.2.2
  have hp' : 0 < (env "a"*env "c").re := by
    simpa [ac, a, c, evalWithPowers, principalI, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex] using hp
  exact (nonzero_factors_of_pos_product hp').2

/-- The old certificate even works without either selection test if the
coefficient in the literal inverse is nonzero. -/
theorem holds_of_nonzero_scale :
    ({parent with conditions := [.ne c (.int 0)]}).HoldsForAllExponentsWithHeads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads .complex := by
  apply principal_reduction_conditions_from_source rfl rfl rfl ?_
    rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex
  intro E env t hc _ p hp
  have he := (hc (.ne c (.int 0)) (by simp)).2.2
  change p ∈ [rootTest] at hp
  rw [List.mem_singleton.mp hp]
  exact root_test_of_nonzero E env (by simpa [c, evalWithPowers, principalI,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using he)

end WrittenXSquaredOverQuartic

open WrittenXSquaredOverQuartic

/-- The 4.17.3.0 rule with its literal result and written selectors. -/
def rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { parent with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:23"
    id := parent.id ++ "AsPrinted"
    conditions := tests }

noncomputable def rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads

/-- The original is valid over ℂ: the written product excludes a zero
literal divisor and the principal square root then has a value. -/
theorem rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted.heads .complex := by
  have h := principal_reduction_conditions_from_source (r := parent) (cs := tests) rfl rfl rfl
    (fun E env _ hc _ p hp => by
      change p ∈ [rootTest] at hp
      rw [List.mem_singleton.mp hp]
      exact root_test_of_nonzero E env (scale_nonzero_of_written E env hc))
    rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex
  exact h

noncomputable abbrev sample : String → ℂ := fun k => if k = "b" then 0 else 1

/-- The written selectors have a regular source: `x²/(1+x⁴)` near `1`.
This witness concerns nonvacuity only, not the validity of the rewrite.
The proof uses the same literal denominator as the statement. -/
theorem xsquared_over_quartic_written_source :
    (CoverageReading.complex HeadInterpretation.none).SourceAt
      rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted sample 1 := by
  constructor
  · norm_num [CoverageReading.complex, rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted,
      tests, disc, ac, a, b, c, sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.closed,
      PrincipalDomain.complex, Expr.variesWith, Expr.varList, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, evalWithPowers, PowerExtension.complexWithHeads,
      Complex.cpow_ofNat, intValue?_eq_some_iff]
  · have hn : ∀ᶠ t : ℂ in 𝓝 1, 1+t^4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun t : ℂ => 1+t^4) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
    filter_upwards [hn] with t ht
    have h0 := Complex.slitPlane_ne_zero ht
    norm_num [CoverageReading.complex, rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansionAsPrinted,
      parent, rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion, sample,
      HasValueOffCuts, evalWithPowers, Expr.closed, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      Function.update, intValue?_eq_some_iff, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, ht, h0]

end OSR.Rubi
