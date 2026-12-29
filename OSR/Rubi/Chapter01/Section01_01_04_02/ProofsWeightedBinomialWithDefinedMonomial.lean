module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules005To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BasePowers
import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-! # The weighted binomial split on the domain of its residual monomial -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem monomialDefined_of_compatible_scale (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P)
    {cs : List Condition} {F : Expr}
    (hb : hasCondition cs (.or (.or (.nint (.var "n")) (.nint (.var "j"))) (.or (.int (.var "m")) (.gt (.var "c") (.int 0)))) = true)
    (hn : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (hj : Expr.occurs (.pow (.var "x") (.var "j")) F = true)
    (hs : Expr.occurs (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) F = true) :
    MonomialDefined I P cs F "m" := by
  intro env hc x hF
  have hBranch : ((¬ ∃ k : ℤ, env "n" = k) ∨ (¬ ∃ k : ℤ, env "j" = k)) ∨ ((∃ k : ℤ, env "m" = k) ∨ I.lt 0 (env "c")) := by
    simpa [ConditionHolds, TermIsDefined, exprValue] using hc.conditionHolds_of_contains_condition hb
  rcases hBranch with (hNonint | hNonint) | hScale
  · exact A _ (L.powDefined_x_of_pow_occurs (by decide : "n" ≠ "x") hF hn) hNonint
  · exact A _ (L.powDefined_x_of_pow_occurs (by decide : "j" ≠ "x") hF hj) hNonint
  · have h := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) hF (by simpa [Expr.isArgList] using hs)
    exact U _ _ _ hScale (by simpa [TermIsDefined, exprValue, Expr.closed] using h)

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:7"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
      .ne (.var "c") (.int 0),
      .or (.or (.nint (.var "n")) (.nint (.var "j"))) (.or (.int (.var "m")) (.gt (.var "c") (.int 0)))] }

private theorem rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x"
      rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.conditions
      rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.body
      rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.result
      rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide) (by decide))

noncomputable def rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.heads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.heads, rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ =>
    rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.heads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial.heads, rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ =>
    rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

end OSR.Rubi
