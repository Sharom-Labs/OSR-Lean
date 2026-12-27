module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-!
# Rubi section 2.3: a constant taken out of a power

Over ℝ the normalized base may be constant, in particular when `F = 1`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Only the scale `a` needs to be invertible and compatible with the power. -/
def rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection : CalculusRule := { rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting with
  id := "integration.rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:52"
  conditions := [.or (.int (.var "p")) (.defined (.app1 .ln (.var "a"))),
    .ne (.var "a") (.int 0)] }

def rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.heads : List HeadSemantics := rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.heads

private def exponentialTerm : Expr :=
  .pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))

private def originalBase : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") exponentialTerm)

private def normalizedBase : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) exponentialTerm)

private theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.conditions
      originalBase
      originalBase
      normalizedBase
      normalizedBase
      (.var "a") := by
  intro env hcs c1 c0 y hu
  simp only [originalBase, normalizedBase, exponentialTerm] at hu ⊢
  read_values at c1 c0 hu ⊢
  split_bases L

private theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.body G normalizedBase)
    (hv : ContinuousIn S normalizedBase) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.conditions G rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.result rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.integrals :=
  S.reductionHolds_power_quotient L originalBase
      originalBase
      normalizedBase
      normalizedBase
      (.var "a")
      (.var "p") []
    (by decide) (by decide) hG hv
    (rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection_integrand_splits L)

theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.heads rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.heads, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.heads], fun E _ =>
    rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _) fun h => h.elim⟩

/-- At `F = 1` the normalized base is constant but the other exponential is not. -/
def exponentialScaleSample : String → ℝ
  | "F" => 1
  | "G" => 2
  | "p" => 1 / 2
  | _ => 1

theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection_instance :
    (∀ c ∈ rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real exponentialScaleSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update exponentialScaleSample "x" 1) rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real exponentialScaleSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, exponentialScaleSample, FieldInterpretation.real]
  · norm_num [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithoutSelection, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting,
      DefinedWithPowers, evalWithPowers, exponentialScaleSample, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  · intro h
    have hF := h (.ne (.var "F") (.int 1)) (by simp [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, exponentialScaleSample] at hF

end OSR.Rubi
