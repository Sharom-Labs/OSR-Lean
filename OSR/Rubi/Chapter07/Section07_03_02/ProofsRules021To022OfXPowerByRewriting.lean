module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules013To022
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 7.3.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.conditions G rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.result rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads], fun E _ =>
    rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.conditions G rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.result rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ =>
    rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

end OSR.Rubi
