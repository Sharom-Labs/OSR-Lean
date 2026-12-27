module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules030To042WithPowersOfQuadraticInCosOrSin
public import OSR.Toolkit.RealNestedPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Flatten the nested trigonometric power on its full real domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewriting
    (nestedTrigBase .sin) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .sin) true) (some (nestedTrigLinearWeight (nestedTrigBase .sin)))

theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAbsoluteBase_holds_real :
    rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_sin.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingAbsoluteBase (-Real.pi/2) := by
  refine nestedTrigExample _ (nestedTrigBase .sin) true true _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  change Real.sin (-Real.pi / 2) = -1
  rw [neg_div,Real.sin_neg,Real.sin_pi_div_two]

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewriting
    (nestedTrigBase .cos) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .cos) true) (some (nestedTrigLinearWeight (nestedTrigBase .cos)))

theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAbsoluteBase_holds_real :
    rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_cos.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingAbsoluteBase (Real.pi) := by
  refine nestedTrigExample _ (nestedTrigBase .cos) true true _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_cos.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  exact Real.cos_pi

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewriting
    (nestedTrigBase .sin) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .sin) false) (some (nestedTrigLinearWeight (nestedTrigBase .sin)))

theorem rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAbsoluteBase_holds_real :
    rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_sin.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingAbsoluteBase (-Real.pi/2) := by
  refine nestedTrigExample _ (nestedTrigBase .sin) false true _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  change Real.sin (-Real.pi / 2) = -1
  rw [neg_div,Real.sin_neg,Real.sin_pi_div_two]

/-- Flatten to a power of the absolute trigonometric base, without parameter guards. -/
def rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewriting
    (nestedTrigBase .cos) "b" "p" "m" (nestedTrigWeight (nestedTrigBase .cos) false) (some (nestedTrigLinearWeight (nestedTrigBase .cos)))

theorem rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAbsoluteBase_holds_real :
    rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t _
  simp only [nestedTrigBase,exprValue,Function.update_self,Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  exact Real.continuous_cos.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)

/-- The printed flattened power has a negative base with exponent `-10/3` here. -/
theorem rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAbsoluteBase_instance :
    NestedTrigExample rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingAbsoluteBase (Real.pi) := by
  refine nestedTrigExample _ (nestedTrigBase .cos) false true _ rfl rfl ?_
  simp only [nestedTrigBase,evalWithPowers,DefinedWithPowers,nestedTrigExampleEnv,String.reduceEq,Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"), ite_true,ite_false,one_mul,add_zero,true_and]
  refine ⟨Real.continuous_cos.continuousAt.comp (continuousAt_id.const_add _), ?_, .of_forall fun _ => trivial⟩
  exact Real.cos_pi

end OSR.Rubi
