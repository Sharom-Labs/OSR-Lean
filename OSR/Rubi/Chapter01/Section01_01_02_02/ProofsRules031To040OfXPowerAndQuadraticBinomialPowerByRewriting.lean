module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules008To040
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.2.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.conditions G rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.conditions G rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.conditions G rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.result rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.heads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.heads], fun E _ =>
    rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.heads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.heads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_off_all_cuts

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.conditions G rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_integrand_splits L)

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.heads]) (fun E => rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

/-- The scale is still defined when the binomial's quadratic coefficient vanishes. -/
def rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial : CalculusRule :=
  { rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:41"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "a"))),
    .ne (.var "a") (.int 0)] }

noncomputable def rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.heads : List HeadSemantics := rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.conditions G rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.result rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial_integrand_splits L)

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial_holds_real :
    rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.HoldsForAllExponentsWithHeads
      rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.heads, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "b" then 0 else 1
    (∀ c ∈ rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial.body := by
  norm_num [rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantBinomial, rubi01_01_02_02Rule040XPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

end OSR.Rubi
