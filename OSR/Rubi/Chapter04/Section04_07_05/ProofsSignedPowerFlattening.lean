module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealPowers

@[expose] public section

/-! # Signed real power flattening

The magnitude powers can be flattened unconditionally. Keep the sign of the
original outer base in a separate factor: if this base is negative, definedness
already guarantees an integer outer exponent. This does not require an integer
part function `k`, or any continuity of the free functions.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem abs_rpow_eq_rpow_abs_of_defined {x p : ℝ} (h : RealPowerIsDefined x p) :
    |x ^ p| = |x| ^ p := by
  rcases h with hx | ⟨-, j, rfl⟩
  · rw [abs_of_pos hx, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  · rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]

private theorem rpow_sign_split {x p : ℝ} (h : RealPowerIsDefined x p) :
    RealPowerIsDefined (x * |x|⁻¹) p ∧
      x ^ p = (x * |x|⁻¹) ^ p * |x| ^ p := by
  rcases h with hx | ⟨hx, j, rfl⟩
  · simp [abs_of_pos hx, hx.ne', Real.one_rpow, RealPowerIsDefined]
  · refine ⟨.of_int_exponent (mul_ne_zero hx (inv_ne_zero (abs_ne_zero.2 hx))) j, ?_⟩
    rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow,
      mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hx), mul_one]

private theorem rpow_mul_rpow_signed_flatten {a v m n : ℝ}
    (h : RealPowerIsDefined v m) (hN : RealPowerIsDefined (a * v ^ m) n) :
    (a * v ^ m) ^ n = |a| ^ n * (((a * v ^ m) * |a * v ^ m|⁻¹) ^ n * |v| ^ (m * n)) := by
  rw [(rpow_sign_split hN).2, abs_mul, abs_rpow_eq_rpow_abs_of_defined h,
    Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_mul (abs_nonneg _)]
  ring

private theorem rpow_const_mul_signed_flatten {a v p : ℝ}
    (h : RealPowerIsDefined (a * v) p) :
    (a * v) ^ p = |a| ^ p * (((a * v) * |a * v|⁻¹) ^ p * |v| ^ p) := by
  rw [(rpow_sign_split h).2, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  ring

private theorem rpow_two_factors_signed_flatten {v w m n p : ℝ}
    (hv : RealPowerIsDefined v m) (hw : RealPowerIsDefined w n)
    (h : RealPowerIsDefined (v ^ m * w ^ n) p) :
    (v ^ m * w ^ n) ^ p = ((v ^ m * w ^ n) * |v ^ m * w ^ n|⁻¹) ^ p *
      (|v| ^ (m * p) * |w| ^ (n * p)) := by
  rw [(rpow_sign_split h).2, abs_mul, abs_rpow_eq_rpow_abs_of_defined hv, abs_rpow_eq_rpow_abs_of_defined hw,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
    Real.rpow_mul (abs_nonneg _), Real.rpow_mul (abs_nonneg _)]

local notation "mulExpr" => Expr.app2 BinaryOperation.mul
local notation "varExpr" => Expr.var
local notation "absExpr" => Expr.app1 UnaryOperation.abs
def signPower (z p : Expr) : Expr := .pow (mulExpr z (.pow (absExpr z) (.int (-1)))) p
def signedLinearBase : Expr := mulExpr (varExpr "b")
  (.fn "F" (.args [.app2 .add (varExpr "c") (mulExpr (varExpr "d") (varExpr "x"))]))
def signedPowerFunctionAtX (name : String) : Expr := .fn name (.args [varExpr "x"])
def nestedSignedPower : Expr :=
  let m := varExpr "p"
  let n := varExpr "n"
  mulExpr (signPower (mulExpr (varExpr "a") (.pow signedLinearBase m)) n)
    (.pow (absExpr signedLinearBase) (mulExpr m n))

/-- RUBI 4.7.5 #14: separate sign and magnitude without an integer-part parameter. -/
def rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude : CalculusRule :=
  { rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting with
    id := "integration.rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude"
    conditions := []
    result := mulExpr (.pow (absExpr (varExpr "a")) (varExpr "n")) (varExpr "I1")
    integrals := [("I1", nestedSignedPower)]
    description := "RUBI 4.7.5 #14, signed magnitude" }

def rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude_holds_real :
    rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude.HoldsForAllExponentsWithHeads rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env _ _ _ =>
    ⟨|env "a"| ^ env "n", .of_forall fun x h => ?_⟩
  simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude, rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, nestedSignedPower, signedLinearBase, signedPowerFunctionAtX, signPower,
    AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_one, Int.cast_neg, zpow_neg_one,
    Bool.and_self, IsEmpty.forall_iff, forall_const, Int.reduceLT, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, realWithHeads_pow, pow_defined_iff_real, abs_ne_zero, imp_true_iff] at h ⊢
  obtain ⟨hv, hN⟩ := h
  exact ⟨⟨⟨⟨hv, hv, hN.ne_zero⟩, (rpow_sign_split hN).1⟩, hv.1, .inl (abs_pos.2 hv.2.ne_zero)⟩,
    .inl (abs_pos.2 (left_ne_zero_of_mul hN.ne_zero)), (rpow_mul_rpow_signed_flatten hv.2 hN).symm⟩

/-- RUBI 4.7.5 #64: separate sign and magnitude without an integer-part parameter. -/
def rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude : CalculusRule :=
  { rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting with
    id := "integration.rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude"
    conditions := []
    result := mulExpr (.pow (absExpr (varExpr "a")) (varExpr "n")) (varExpr "I1")
    integrals := [("I1", mulExpr (signedPowerFunctionAtX "u") nestedSignedPower)]
    description := "RUBI 4.7.5 #64, signed magnitude" }

def rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude_holds_real :
    rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude.HoldsForAllExponentsWithHeads rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env _ _ _ =>
    ⟨|env "a"| ^ env "n", .of_forall fun x h => ?_⟩
  simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude, rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, nestedSignedPower, signedLinearBase, signedPowerFunctionAtX, signPower,
    AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_one, Int.cast_neg, zpow_neg_one,
    Bool.and_self, IsEmpty.forall_iff, forall_const, Int.reduceLT, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, realWithHeads_pow, pow_defined_iff_real, abs_ne_zero, imp_true_iff] at h ⊢
  obtain ⟨hu, hv, hN⟩ := h
  refine ⟨⟨hu, ⟨⟨hv, hv, hN.ne_zero⟩, (rpow_sign_split hN).1⟩, hv.1, .inl (abs_pos.2 hv.2.ne_zero)⟩,
    .inl (abs_pos.2 (left_ne_zero_of_mul hN.ne_zero)), ?_⟩
  rw [rpow_mul_rpow_signed_flatten hv.2 hN]
  ring

/-- RUBI 4.7.5 #67: separate sign and magnitude without an integer-part parameter. -/
def rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude : CalculusRule :=
  { rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting with
    id := "integration.rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude"
    conditions := []
    result := mulExpr (.pow (absExpr (varExpr "a")) (varExpr "p")) (varExpr "I1")
    integrals := [("I1", mulExpr (signedPowerFunctionAtX "u") (mulExpr (signPower (mulExpr (varExpr "a") (signedPowerFunctionAtX "v")) (varExpr "p"))
      (.pow (absExpr (signedPowerFunctionAtX "v")) (varExpr "p"))))]
    description := "RUBI 4.7.5 #67, signed magnitude" }

def rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude_holds_real :
    rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude.HoldsForAllExponentsWithHeads rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env _ _ _ =>
    ⟨|env "a"| ^ env "p", .of_forall fun x h => ?_⟩
  simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, nestedSignedPower, signedLinearBase, signedPowerFunctionAtX, signPower,
    AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_one, Int.cast_neg, zpow_neg_one,
    Bool.and_self, IsEmpty.forall_iff, forall_const, Int.reduceLT, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, realWithHeads_pow, pow_defined_iff_real, abs_ne_zero, imp_true_iff] at h ⊢
  obtain ⟨hu, hv, hP⟩ := h
  refine ⟨⟨hu, ⟨⟨hv, hv, hP.ne_zero⟩, (rpow_sign_split hP).1⟩, hv,
    .inl (abs_pos.2 (right_ne_zero_of_mul hP.ne_zero))⟩,
    .inl (abs_pos.2 (left_ne_zero_of_mul hP.ne_zero)), ?_⟩
  rw [rpow_const_mul_signed_flatten hP]
  ring

/-- RUBI 4.7.5 #69: separate sign and magnitude without an integer-part parameter. -/
def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude : CalculusRule :=
  { rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting with
    id := "integration.rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude"
    conditions := []
    result := mulExpr (.int 1) (varExpr "I1")
    integrals := [("I1", mulExpr (signedPowerFunctionAtX "u") (mulExpr
      (signPower (mulExpr (.pow (signedPowerFunctionAtX "v") (varExpr "m")) (.pow (signedPowerFunctionAtX "w") (varExpr "n"))) (varExpr "p"))
      (mulExpr (.pow (absExpr (signedPowerFunctionAtX "v")) (mulExpr (varExpr "m") (varExpr "p")))
        (.pow (absExpr (signedPowerFunctionAtX "w")) (mulExpr (varExpr "n") (varExpr "p"))))))]
    description := "RUBI 4.7.5 #69, signed magnitude" }

def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude_holds_real :
    rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude.HoldsForAllExponentsWithHeads rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env _ _ _ =>
    ⟨1, .of_forall fun x h => ?_⟩
  simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, nestedSignedPower, signedLinearBase, signedPowerFunctionAtX, signPower,
    AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_one, Int.cast_neg, zpow_neg_one,
    Bool.and_self, IsEmpty.forall_iff, forall_const, Int.reduceLT, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, realWithHeads_pow, pow_defined_iff_real, abs_ne_zero, imp_true_iff] at h ⊢
  obtain ⟨hu, hVW, hP⟩ := h
  refine ⟨⟨hu, ⟨⟨hVW, hVW, hP.ne_zero⟩, (rpow_sign_split hP).1⟩,
    ⟨hVW.1.1, .inl (abs_pos.2 hVW.1.2.ne_zero)⟩,
    hVW.2.1, .inl (abs_pos.2 hVW.2.2.ne_zero)⟩, ?_⟩
  rw [rpow_two_factors_signed_flatten hVW.1.2 hVW.2.2 hP, one_mul]

private noncomputable def signedPowerSampleEnv (caseId : Nat) : String → ℝ
  | "a" => if caseId = 2 then -1 else 1
  | "n" => if caseId < 2 then 1 / 4 else 1
  | "p" => if caseId < 2 then 2 else 1 / 2
  | _ => 1

private noncomputable def signedPowerSampleHeads : HeadInterpretation ℝ :=
  realFunctionsOfHeads fun f _ => if f = "u" then 1 else -1

private theorem half_not_integer : ¬ ∃ j : ℤ, (1 / 2 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h₁ : (0 : ℝ) < (j : ℝ) := by linarith
  have h₂ : (j : ℝ) < 1 := by linarith
  exact (not_lt_of_ge (Int.add_one_le_of_lt (show 0 < j by exact_mod_cast h₁))) (by exact_mod_cast h₂)

/-- This instance has body 1; the printed remaining integrand needs a square root of -1. -/
private theorem signed_power_plain_applies_real :
    let I := FieldInterpretation.real.withHeadInterpretation signedPowerSampleHeads
    let P := PowerExtension.realWithHeads signedPowerSampleHeads
    let env := signedPowerSampleEnv 0
    let r := rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      ¬ DefinedWithPowers I P env rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.integrals.head!.2 := by
  simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingSignedMagnitude, rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, List.head!_cons,
    List.not_mem_nil, false_implies, implies_true, true_and]
  simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.closed,
    Bool.false_eq_true, ite_false, false_or, true_and, and_true, realWithHeads_pow, pow_defined_iff_real,
    withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]

  norm_num [signedPowerSampleEnv, signedPowerSampleHeads, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, RealPowerIsDefined, half_not_integer, Real.rpow_two]
  exact ⟨2, by norm_num⟩

/-- This instance has body 1; the printed remaining integrand needs a square root of -1. -/
private theorem signed_power_weighted_applies_real :
    let I := FieldInterpretation.real.withHeadInterpretation signedPowerSampleHeads
    let P := PowerExtension.realWithHeads signedPowerSampleHeads
    let env := signedPowerSampleEnv 1
    let r := rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      ¬ DefinedWithPowers I P env rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.integrals.head!.2 := by
  simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingSignedMagnitude, rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, List.head!_cons,
    List.not_mem_nil, false_implies, implies_true, true_and]
  simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.closed,
    Bool.false_eq_true, ite_false, false_or, true_and, and_true, realWithHeads_pow, pow_defined_iff_real,
    withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]

  norm_num [signedPowerSampleEnv, signedPowerSampleHeads, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, RealPowerIsDefined, half_not_integer, Real.rpow_two]
  exact ⟨2, by norm_num⟩

/-- This instance has body 1; the printed remaining integrand needs a square root of -1. -/
private theorem signed_power_constant_applies_real :
    let I := FieldInterpretation.real.withHeadInterpretation signedPowerSampleHeads
    let P := PowerExtension.realWithHeads signedPowerSampleHeads
    let env := signedPowerSampleEnv 2
    let r := rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      ¬ DefinedWithPowers I P env rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting.integrals.head!.2 := by
  simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingSignedMagnitude, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, List.head!_cons,
    List.not_mem_nil, false_implies, implies_true, true_and]
  simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.closed,
    Bool.false_eq_true, ite_false, false_or, true_and, and_true, realWithHeads_pow, pow_defined_iff_real,
    withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]

  norm_num [signedPowerSampleEnv, signedPowerSampleHeads, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, RealPowerIsDefined, half_not_integer, Real.rpow_two]

/-- This instance has body 1; the printed remaining integrand needs a square root of -1. -/
private theorem signed_power_pair_applies_real :
    let I := FieldInterpretation.real.withHeadInterpretation signedPowerSampleHeads
    let P := PowerExtension.realWithHeads signedPowerSampleHeads
    let env := signedPowerSampleEnv 3
    let r := rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      ¬ DefinedWithPowers I P env rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.integrals.head!.2 := by
  simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingSignedMagnitude, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, List.head!_cons,
    List.not_mem_nil, false_implies, implies_true, true_and]
  simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.closed,
    Bool.false_eq_true, ite_false, false_or, true_and, and_true, realWithHeads_pow, pow_defined_iff_real,
    withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]

  norm_num [signedPowerSampleEnv, signedPowerSampleHeads, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, RealPowerIsDefined, half_not_integer, Real.rpow_two]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
