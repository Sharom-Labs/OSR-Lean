module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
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
    (hb : hasCondition cs (.or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "d") (.int 0)))) = true)
    (hn : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (hs : Expr.occurs (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) F = true) :
    MonomialDefined I P cs F "m" := by
  intro env hc x hF
  have hBranch : (¬ ∃ k : ℤ, env "n" = k) ∨ ((∃ k : ℤ, env "m" = k) ∨ I.lt 0 (env "d")) := by
    simpa [ConditionHolds, TermIsDefined, exprValue] using hc.conditionHolds_of_contains_condition hb
  rcases hBranch with hNonint | hScale
  · exact A _ (L.powDefined_x_of_pow_occurs (by decide : "n" ≠ "x") hF hn) hNonint
  · have h := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) hF (by simpa [Expr.isArgList] using hs)
    exact U _ _ _ hScale (by simpa [TermIsDefined, exprValue, Expr.closed] using h)

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:7"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "d") (.int 0),
      .int (.fn "k" (.args [(.var "m")])),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "d") (.int 0)))] }

private theorem rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.conditions rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.body rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.result rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Version4_16Rule007XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m:9"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "d") (.int 0),
      .int (.fn "k" (.args [(.var "m")])),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "d") (.int 0)))] }

private theorem rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.conditions rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.body rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.result rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule009XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:21"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "d") (.int 0),
      .int (.fn "k" (.args [(.var "m")])),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "d") (.int 0)))] }

private theorem rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.conditions rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.body rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.result rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule031XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:23"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "d") (.int 0),
      .int (.fn "k" (.args [(.var "m")])),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "d") (.int 0)))] }

private theorem rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.conditions rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.body rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.result rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial.heads, rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule033XPowerTimesTrinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

end OSR.Rubi
