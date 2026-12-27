module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules028To031
public import OSR.Toolkit.RealNestedPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Flatten powers of secant and cosecant on their full real domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Flatten using the absolute scaled base, without parameter guards. -/
def rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewriting
    (.app2 .mul (.var "b") (nestedTrigBase .sec)) "a" "p" "m" (nestedTrigWeight (nestedTrigBase .sec) true)
    none

theorem rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAbsoluteBase_holds_real :
    rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env x hx
  simp only [nestedTrigBase, TermIsDefined, exprValue, Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), true_and] at hx ⊢
  have h : Real.cos (env "e" + env "f" * x) ≠ 0 := hx
  simp only [TrigAndExpLaws.real.sec_eq]
  exact ((Real.continuous_cos.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)).inv₀ h).const_mul _

/-- The printed flattened power lacks a value at the negative trigonometric base. -/
theorem rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAbsoluteBase_instance :
    NestedReciprocalTrigExample rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingAbsoluteBase false (Real.pi) := by
  refine nestedReciprocalTrigExample _ (nestedTrigBase .sec) false true _ rfl rfl ?_
  simp only [nestedTrigBase, evalWithPowers, DefinedWithPowers, nestedReciprocalTrigEnv,
    String.reduceEq, Function.update_self, Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x"), ite_true, ite_false, Bool.false_eq_true, one_mul,
    true_and, TrigAndExpLaws.real.sec_eq]
  let g (v : ℝ) := Real.cos ((Real.pi) + v)
  have hg : ContinuousAt g 0 := Real.continuous_cos.continuousAt.comp (continuousAt_id.const_add _)
  have hw : g 0 = -1 := by
    change Real.cos ((Real.pi) + 0) = -1
    rw [add_zero]
    exact Real.cos_pi
  have hn : g 0 ≠ 0 := by rw [hw]; norm_num
  exact ⟨hg.inv₀ hn, by change (g 0)⁻¹ = -1; rw [hw]; norm_num, hg.eventually_ne hn⟩

/-- Flatten using the absolute scaled base, without parameter guards. -/
def rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewriting
    (.app2 .mul (.var "b") (nestedTrigBase .csc)) "a" "p" "m" (nestedTrigWeight (nestedTrigBase .csc) true)
    none

theorem rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAbsoluteBase_holds_real :
    rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env x hx
  simp only [nestedTrigBase, TermIsDefined, exprValue, Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), true_and] at hx ⊢
  have h : Real.sin (env "e" + env "f" * x) ≠ 0 := hx
  simp only [TrigAndExpLaws.real.csc_eq]
  exact ((Real.continuous_sin.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)).inv₀ h).const_mul _

/-- The printed flattened power lacks a value at the negative trigonometric base. -/
theorem rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAbsoluteBase_instance :
    NestedReciprocalTrigExample rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingAbsoluteBase false (-Real.pi / 2) := by
  refine nestedReciprocalTrigExample _ (nestedTrigBase .csc) false true _ rfl rfl ?_
  simp only [nestedTrigBase, evalWithPowers, DefinedWithPowers, nestedReciprocalTrigEnv,
    String.reduceEq, Function.update_self, Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x"), ite_true, ite_false, Bool.false_eq_true, one_mul,
    true_and, TrigAndExpLaws.real.csc_eq]
  let g (v : ℝ) := Real.sin ((-Real.pi / 2) + v)
  have hg : ContinuousAt g 0 := Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
  have hw : g 0 = -1 := by
    change Real.sin ((-Real.pi / 2) + 0) = -1
    rw [add_zero]
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hn : g 0 ≠ 0 := by rw [hw]; norm_num
  exact ⟨hg.inv₀ hn, by change (g 0)⁻¹ = -1; rw [hw]; norm_num, hg.eventually_ne hn⟩

/-- Flatten using the absolute scaled base, without parameter guards. -/
def rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewriting
    (.app2 .mul (.var "b") (nestedTrigBase .sec)) "a" "p" "m" (nestedTrigWeight (nestedTrigBase .sec) false)
    none

theorem rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAbsoluteBase_holds_real :
    rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env x hx
  simp only [nestedTrigBase, TermIsDefined, exprValue, Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), true_and] at hx ⊢
  have h : Real.cos (env "e" + env "f" * x) ≠ 0 := hx
  simp only [TrigAndExpLaws.real.sec_eq]
  exact ((Real.continuous_cos.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)).inv₀ h).const_mul _

/-- The printed flattened power lacks a value at the negative trigonometric base. -/
theorem rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAbsoluteBase_instance :
    NestedReciprocalTrigExample rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingAbsoluteBase false (Real.pi) := by
  refine nestedReciprocalTrigExample _ (nestedTrigBase .sec) false false _ rfl rfl ?_
  simp only [nestedTrigBase, evalWithPowers, DefinedWithPowers, nestedReciprocalTrigEnv,
    String.reduceEq, Function.update_self, Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x"), ite_true, ite_false, Bool.false_eq_true, one_mul,
    true_and, TrigAndExpLaws.real.sec_eq]
  let g (v : ℝ) := Real.cos ((Real.pi) + v)
  have hg : ContinuousAt g 0 := Real.continuous_cos.continuousAt.comp (continuousAt_id.const_add _)
  have hw : g 0 = -1 := by
    change Real.cos ((Real.pi) + 0) = -1
    rw [add_zero]
    exact Real.cos_pi
  have hn : g 0 ≠ 0 := by rw [hw]; norm_num
  exact ⟨hg.inv₀ hn, by change (g 0)⁻¹ = -1; rw [hw]; norm_num, hg.eventually_ne hn⟩

/-- Flatten using the absolute scaled base, without parameter guards. -/
def rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewriting
    (.app2 .mul (.var "b") (nestedTrigBase .csc)) "a" "p" "m" (nestedTrigWeight (nestedTrigBase .csc) false)
    none

theorem rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAbsoluteBase_holds_real :
    rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env x hx
  simp only [nestedTrigBase, TermIsDefined, exprValue, Function.update_self,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), true_and] at hx ⊢
  have h : Real.sin (env "e" + env "f" * x) ≠ 0 := hx
  simp only [TrigAndExpLaws.real.csc_eq]
  exact ((Real.continuous_sin.continuousAt.comp ((continuousAt_id.const_mul _).const_add _)).inv₀ h).const_mul _

/-- The printed flattened power lacks a value at the negative trigonometric base. -/
theorem rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAbsoluteBase_instance :
    NestedReciprocalTrigExample rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingAbsoluteBase false (-Real.pi / 2) := by
  refine nestedReciprocalTrigExample _ (nestedTrigBase .csc) false false _ rfl rfl ?_
  simp only [nestedTrigBase, evalWithPowers, DefinedWithPowers, nestedReciprocalTrigEnv,
    String.reduceEq, Function.update_self, Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x"), ite_true, ite_false, Bool.false_eq_true, one_mul,
    true_and, TrigAndExpLaws.real.csc_eq]
  let g (v : ℝ) := Real.sin ((-Real.pi / 2) + v)
  have hg : ContinuousAt g 0 := Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
  have hw : g 0 = -1 := by
    change Real.sin ((-Real.pi / 2) + 0) = -1
    rw [add_zero]
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hn : g 0 ≠ 0 := by rw [hw]; norm_num
  exact ⟨hg.inv₀ hn, by change (g 0)⁻¹ = -1; rw [hw]; norm_num, hg.eventually_ne hn⟩

end OSR.Rubi
