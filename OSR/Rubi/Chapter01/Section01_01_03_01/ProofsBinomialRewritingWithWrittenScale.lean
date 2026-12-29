module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules003To057AndUnreleasedRule066AndVersion4_16Rules007To011
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-! # Pulling out the written binomial scale over the reals -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the written scalar divisor and power-domain conditions, not the dispatch tests. -/
def rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale : CalculusRule :=
  { rubi01_01_03_01Rule045BinomialPowerRewriting with
    id := "integration.rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:43"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
      .or (.int (.var "p")) (.defined (.app1 .ln (.var "a"))),
      .ne (.var "a") (.int 0)] }

noncomputable def rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.heads : List HeadSemantics := rubi01_01_03_01Rule045BinomialPowerRewriting.heads

private theorem rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

private theorem rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.conditions G rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.result rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale_integrand_splits L)

theorem rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.heads rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale.heads, rubi01_01_03_01Rule045BinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_01Rule045BinomialPowerRewritingWithWrittenScale_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

end OSR.Rubi
