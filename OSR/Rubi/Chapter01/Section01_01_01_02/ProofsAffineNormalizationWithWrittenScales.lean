module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-! # Affine normalizations with only their required divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Drop the slope test not used by the written normalizing factor. -/
def rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase : CalculusRule := { rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting with
  id := "integration.rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:28"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0)] }

/-- The original head list. -/
noncomputable def rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.conditions G rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.result rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase_integrand_splits L)

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase_holds_real : rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.heads, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads], fun E _ =>
    rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingWithPossiblyConstantAffineBase, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- Drop the slope test not used by the written normalizing factor. -/
def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale : CalculusRule := { rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting with
  id := "integration.rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:29"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.defined (.app1 .ln (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1)))))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1)))) (.int 0)] }

/-- The original head list. -/
noncomputable def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.heads : List HeadSemantics := rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.conditions
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1)))) := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.body G (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
      (.var "x")) (.pow (.var "c") (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.conditions G rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.result rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1))))
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale_integrand_splits L)

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale_holds_real : rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.heads, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads], fun E _ =>
    rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale.body := by
  norm_num [rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithDefinedScale, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

/-- Drop the slope test not used by the written normalizing factor. -/
def rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase : CalculusRule := { rubi01_01_01_02Rule050TwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:50"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.defined (.app1 .ln (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))))),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0)] }

/-- The original head list. -/
noncomputable def rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := rubi01_01_01_02Rule050TwoLinearPowersRewriting.heads

theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.conditions G rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.result rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.integrals :=
  S.reductionHolds_integer_part_with_inverse_constant L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real : rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.heads, rubi01_01_01_02Rule050TwoLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_01_02Rule050TwoLinearPowersRewritingWithPossiblyConstantAffineBase, rubi01_01_01_02Rule050TwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- Drop the slope test not used by the written normalizing factor. -/
def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase : CalculusRule := { rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:32"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.defined (.app1 .ln (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))))),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0)] }

/-- The original head list. -/
noncomputable def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.conditions G rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.result rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.integrals :=
  S.reductionHolds_integer_part_with_inverse_constant L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real : rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.heads, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingWithPossiblyConstantAffineBase, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- The written real chart of §1.1.1.2 #46 is empty: both orders are
nonintegral, so both powered bases would have to be positive. The written
sign tests on `c` and `-d/(b*c)` prevent this at every real `x`. -/
theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_real_source_impossible (E : HeadInterpretation ℝ)
    (env : String → ℝ) (t : ℝ) (hm : ¬ ∃ k : ℤ, env "m" = k)
    (hn : ¬ ∃ k : ℤ, env "n" = k) (hc : env "c" < 0)
    (hs : -(env "d") * (env "b" * env "c")⁻¹ ≤ 0) :
    ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" t)
      rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.body := by
  intro h
  have positive_bx : 0 < env "b" * t := by
    have hd := h.1.2.2.resolve_left (by simp [Expr.closed])
    change 0 < env "b" * t ∨ _ ∧ ∃ k : ℤ, env "m" = k at hd
    exact hd.resolve_right fun hh => hm hh.2
  have positive_lin : 0 < env "c" + env "d" * t := by
    have hd := h.2.2.2.resolve_left (by simp [Expr.closed])
    change 0 < env "c" + env "d" * t ∨ _ ∧ ∃ k : ℤ, env "n" = k at hd
    exact hd.resolve_right fun hh => hn hh.2
  have hb := left_ne_zero_of_mul positive_bx.ne'
  have he : -(env "d") * (env "b" * env "c")⁻¹ * (env "b" * t) =
      (env "d" * t) * (-(env "c")⁻¹) := by
    field_simp
  have hpos : 0 < (env "d" * t) * (-(env "c")⁻¹) :=
    mul_pos (by linarith) (neg_pos.mpr (inv_lt_zero.mpr hc))
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hs positive_bx.le)) (he.symm ▸ hpos)

end OSR.Rubi
