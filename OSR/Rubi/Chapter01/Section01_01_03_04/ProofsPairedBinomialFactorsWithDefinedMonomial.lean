module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BasePowers
import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-! # Locally constant factors with a defined residual monomial -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem monomialDefined_of_compatible_scale (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P)
    {cs : List Condition} {F : Expr}
    (hb : hasCondition cs (.or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "e") (.int 0)))) = true)
    (hn : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (hs : Expr.occurs (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) F = true) :
    MonomialDefined I P cs F "m" := by
  intro env hc x hF
  have hBranch : (¬ ∃ k : ℤ, env "n" = k) ∨ ((∃ k : ℤ, env "m" = k) ∨ I.lt 0 (env "e")) := by
    simpa [ConditionHolds, TermIsDefined, exprValue] using hc.conditionHolds_of_contains_condition hb
  rcases hBranch with hNonint | hScale
  · exact A _ (L.powDefined_x_of_pow_occurs (by decide : "n" ≠ "x") hF hn) hNonint
  · have h := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) hF (by simpa [Expr.isArgList] using hs)
    exact U _ _ _ hScale (by simpa [TermIsDefined, exprValue, Expr.closed] using h)

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:12"
    conditions := [.ne (.var "e") (.int 0),
      .int (.fn "k" (.args [(.var "m")])),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "e") (.int 0)))] }

private theorem rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.conditions rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.body rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.result rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads, rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads, rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:54"
    conditions := [.ne (.var "e") (.int 0),
      .int (.fn "k" (.args [(.var "m")])),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "e") (.int 0)))] }

private theorem rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.conditions rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.body rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.result rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads, rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads, rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:56"
    conditions := [.ne (.var "e") (.int 0),
      .int (.fn "k" (.args [(.var "m")])),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "e") (.int 0)))] }

private theorem rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.conditions rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.body rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.result rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads, rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial.heads, rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

end OSR.Rubi
