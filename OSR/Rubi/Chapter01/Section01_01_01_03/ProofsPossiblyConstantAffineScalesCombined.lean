module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-! # Normalizing real affine powers without requiring a moving base -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase : CalculusRule :=
  { rubi01_01_01_03Rule079ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:79"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.defined (.app1 .ln (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))))),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 0)] }

def rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions G rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.result rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.integrals :=
  S.reductionHolds_integer_part_with_inverse_constant L (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads], fun E _ =>
    rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase, rubi01_01_01_03Rule079ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update]

def rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase : CalculusRule :=
  { rubi01_01_01_03Rule080ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:80"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "n")])),
    .int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.defined (.app1 .ln (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))))),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0)] }

def rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions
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

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions G rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.result rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.integrals :=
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
    (rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads], fun E _ =>
    rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase, rubi01_01_01_03Rule080ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update]

def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:67"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.defined (.app1 .ln (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))))),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 0)] }

def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase .real :=
  rubi01_01_01_03Rule079ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingWithPossiblyConstantAffineBase, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update]

def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:68"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "n")])),
    .int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.defined (.app1 .ln (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))))),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0)] }

def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.heads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase .real :=
  rubi01_01_01_03Rule080ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_holds_real

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingWithPossiblyConstantAffineBase, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update]

end OSR.Rubi
