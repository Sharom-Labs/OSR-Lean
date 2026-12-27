module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
public import OSR.Toolkit.RealNestedPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Flatten the nested trigonometric power on its full real domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewriting
    (nestedTrigBase .sin) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .sin) true) none

theorem rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewritingAbsoluteBase_holds_real :
    rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_sin.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewritingAbsoluteBase (-Real.pi/2) := by
  refine nestedTrigExample _ (nestedTrigBase .sin) true false _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  change Real.sin (-Real.pi / 2) = -1
  rw [neg_div,Real.sin_neg,Real.sin_pi_div_two]

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewriting
    (nestedTrigBase .cos) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .cos) true) none

theorem rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewritingAbsoluteBase_holds_real :
    rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_cos.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewritingAbsoluteBase (Real.pi) := by
  refine nestedTrigExample _ (nestedTrigBase .cos) true false _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_cos.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  exact Real.cos_pi

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewriting
    (nestedTrigBase .sin) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .sin) false) none

theorem rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewritingAbsoluteBase_holds_real :
    rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_sin.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewritingAbsoluteBase (-Real.pi/2) := by
  refine nestedTrigExample _ (nestedTrigBase .sin) false false _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  change Real.sin (-Real.pi / 2) = -1
  rw [neg_div,Real.sin_neg,Real.sin_pi_div_two]

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewriting
    (nestedTrigBase .cos) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .cos) false) none

theorem rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewritingAbsoluteBase_holds_real :
    rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_cos.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewritingAbsoluteBase (Real.pi) := by
  refine nestedTrigExample _ (nestedTrigBase .cos) false false _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_cos.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  exact Real.cos_pi

end OSR.Rubi
