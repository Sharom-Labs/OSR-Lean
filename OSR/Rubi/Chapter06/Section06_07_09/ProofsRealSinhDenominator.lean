module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules015To028OfLinearPowerByExpansion
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Real division and partial fractions with an affine sinh denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Over the reals the remainder is not zero: its coefficient is `1 + (a/b)^2`. -/
private theorem sinh_division {a b z : ℝ} (hb : b ≠ 0) (hd : a + b * Real.sinh z ≠ 0) :
    (-a * b⁻¹ ^ 2) + b⁻¹ * Real.sinh z + (1 + (a * b⁻¹) ^ 2) * (a + b * Real.sinh z)⁻¹ =
      Real.cosh z ^ 2 * (a + b * Real.sinh z)⁻¹ := by
  have hh := Real.cosh_sq_sub_sinh_sq z
  field_simp
  linear_combination -b ^ 2 * hh

namespace Section06_07_09

def divisionAngle : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
def divisionSinh : Expr := .app1 .sinh divisionAngle
def divisionWeight : Expr := .pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")
def divisionBInv : Expr := .pow (.var "b") (.int (-1))
def divisionDenInv : Expr := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") divisionSinh)) (.int (-1))
def divisionCoeff : Expr := .app2 .add (.int 1) (.pow (.app2 .mul (.var "a") divisionBInv) (.int 2))
def divisionResult : Expr := .app2 .add
  (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow divisionBInv (.int 2))) (.var "I1"))
    (.app2 .mul divisionBInv (.var "I2"))) (.app2 .mul divisionCoeff (.var "I3"))

def divisionIntegrals (fn : UnaryOperation) (shift : ℤ) : List (String × Expr) :=
  let W := .app2 .mul divisionWeight (.pow (.app1 fn divisionAngle) (.app2 .add (.var "n") (.int shift)))
  [("I1", W), ("I2", .app2 .mul W divisionSinh), ("I3", .app2 .mul W divisionDenInv)]

end Section06_07_09

open Section06_07_09

open Lean.Parser.Tactic in
local macro "read_sinh_division" loc:(location)? : tactic =>
  `(tactic| simp [divisionIntegrals, divisionResult, divisionCoeff, divisionDenInv, divisionBInv,
    divisionWeight, divisionSinh, divisionAngle, ConditionHolds, AllConditionsHold, TermIsDefined, AllIntegrandsDefined,
    assignmentWithIntegrals, exprValue, evalWithPowers, DefinedWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one,
    RealFunctions.sech, one_div] $[$loc]?)

/-- Real polynomial division, retaining the remainder. -/
def rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder : CalculusRule :=
  { rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion with
    id := "integration.rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder"
    conditions := [.ne (.var "b") (.int 0)]
    result := divisionResult
    integrals := divisionIntegrals .cosh (-2)
    description := "Real sinh denominator expansion retaining its remainder" }

def rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder.heads : List HeadSemantics := []

theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder_holds_real :
    rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder.HoldsForAllExponentsWithHeads rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder, rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion] at hc hF ⊢
  read_sinh_division at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, (env "c" + env "d" * x) = z at *
  have hC := Real.cosh_pos z
  have h := sinh_division hc hF.2
  refine ⟨⟨⟨hF.1.1, Or.inl hC⟩, hF.2⟩, hc, ?_⟩
  have hpow : Real.cosh z ^ (n + -2) * Real.cosh z ^ 2 = Real.cosh z ^ n := by
    rw [← Real.rpow_two (Real.cosh z), ← Real.rpow_add hC]
    congr 1
    ring
  rw [← hpow, ← inv_pow]
  generalize (env "e" + env "f" * x) ^ env "m" = w
  linear_combination w * Real.cosh z ^ (n + -2) * h

private theorem real_remainder_instance_007 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "c" ∨ s = "x" then 0 else if s = "f" then 2 else 1
    let r := rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansionRealRemainder, rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion, List.mem_singleton, forall_eq]
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, RealPowerIsDefined, RealFunctions.sech]

/-- Real polynomial division, retaining the remainder. -/
def rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder : CalculusRule :=
  { rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion with
    id := "integration.rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder"
    conditions := [.ne (.var "b") (.int 0)]
    result := divisionResult
    integrals := divisionIntegrals .sech 2
    description := "Real sinh denominator expansion retaining its remainder" }

def rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder.heads : List HeadSemantics := []

theorem rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder_holds_real :
    rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder.HoldsForAllExponentsWithHeads rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder, rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion] at hc hF ⊢
  read_sinh_division at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, (env "c" + env "d" * x) = z at *
  have hC := Real.cosh_pos z
  have h := sinh_division hc hF.2
  have hi := inv_pos.mpr hC
  refine ⟨⟨⟨hF.1.1, Or.inl hi⟩, hF.2⟩, hc, ?_⟩
  have hpow : (Real.cosh z)⁻¹ ^ (n + 2) * Real.cosh z ^ 2 = (Real.cosh z)⁻¹ ^ n := by
    rw [Real.rpow_add hi, Real.rpow_two, inv_pow]
    field_simp [hC.ne']
  rw [← hpow, ← inv_pow]
  generalize (env "e" + env "f" * x) ^ env "m" = w
  linear_combination w * (Real.cosh z)⁻¹ ^ (n + 2) * h

private theorem real_remainder_instance_015 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "c" ∨ s = "x" then 0 else if s = "f" then 2 else 1
    let r := rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansionRealRemainder, rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion, List.mem_singleton, forall_eq]
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, RealPowerIsDefined, RealFunctions.sech]

private theorem sinh_partial_fractions {a b z : ℝ} (hb : b ≠ 0) (hd : a + b * Real.sinh z ≠ 0) :
    let T := Real.exp z
    let R := √(a ^ 2 + b ^ 2)
    (b * T + a + R) ≠ 0 ∧ (b * T + a - R) ≠ 0 ∧
      T * (b * T + a + R)⁻¹ + T * (b * T + a - R)⁻¹ - b⁻¹ =
        Real.cosh z * (a + b * Real.sinh z)⁻¹ := by
  dsimp only
  let T := Real.exp z
  let R := √(a ^ 2 + b ^ 2)
  let D := a + b * Real.sinh z
  have ht : T ≠ 0 := (Real.exp_pos z).ne'
  have hD : D ≠ 0 := hd
  have hr : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 2 * T * Real.sinh z = T ^ 2 - 1 := by
    rw [Real.sinh_eq, Real.exp_neg]
    change 2 * T * ((T - T⁻¹) / 2) = T ^ 2 - 1
    field_simp [ht]
  have htc : T - Real.sinh z = Real.cosh z := by
    rw [Real.sinh_eq, Real.cosh_eq]
    dsimp [T]
    ring
  have hprod : (b * T + a + R) * (b * T + a - R) = 2 * b * T * D := by
    dsimp only [D]
    linear_combination -hr - b ^ 2 * hs
  have hp : (b * T + a + R) * (b * T + a - R) ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) ht) hd
  obtain ⟨hplus, hminus⟩ := mul_ne_zero_iff.mp hp
  refine ⟨hplus, hminus, ?_⟩
  change T * (b * T + a + R)⁻¹ + T * (b * T + a - R)⁻¹ - b⁻¹ = Real.cosh z * D⁻¹
  calc
    _ = (2 * T * (b * T + a)) * ((b * T + a + R) * (b * T + a - R))⁻¹ - b⁻¹ := by
      have hsum : 2 * (b * T + a) = (b * T + a + R) + (b * T + a - R) := by ring
      rw [show 2 * T * (b * T + a) = T * (2 * (b * T + a)) by ring, hsum, mul_inv]
      generalize b * T + a + R = U at hplus ⊢
      generalize b * T + a - R = V at hminus ⊢
      field_simp
      ring
    _ = (b * T + a) * (b * D)⁻¹ - b⁻¹ := by rw [hprod]; field_simp [ht, hb, hD]
    _ = _ := by
      field_simp [hD, hb]
      dsimp only [D]
      linear_combination b * htc

namespace Section06_07_09

def divisionExp : Expr := .app1 .exp divisionAngle

def divisionSpan : Expr := .app2 .root
  (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)

def expDen (op : BinaryOperation) : Expr := .app2 op
  (.app2 .add (.app2 .mul (.var "b") divisionExp) (.var "a")) divisionSpan

def expFraction (op : BinaryOperation) : Expr := .app2 .mul
  (.app2 .mul divisionWeight divisionExp) (.pow (expDen op) (.int (-1)))

end Section06_07_09

/-- Factor the exponential quadratic into two real linear factors. -/
def rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions : CalculusRule :=
  { rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction with
    id := "integration.rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions"
    conditions := [.ne (.var "b") (.int 0)]
    result := .app2 .sub (.app2 .add (.var "I1") (.var "I2")) (.app2 .mul divisionBInv (.var "I3"))
    integrals := [("I1", expFraction .add), ("I2", expFraction .sub), ("I3", divisionWeight)]
    description := "Real exponential partial fractions of cosh divided by affine sinh" }

def rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions.heads : List HeadSemantics := []

theorem rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions_holds_real :
    rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions.HoldsForAllExponentsWithHeads
      rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions,
    rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction, expFraction, expDen, divisionExp, divisionSpan] at hc hF ⊢
  read_sinh_division at hc hF ⊢
  obtain ⟨hplus, hminus, he⟩ := sinh_partial_fractions hc hF.2
  have hr : 0 ≤ env "a" ^ 2 + env "b" ^ 2 := by positivity
  refine ⟨⟨⟨hF.1, hr, hplus⟩, ⟨hF.1, hr, hminus⟩, hF.1⟩, hc, ?_⟩
  linear_combination ((env "e" + env "f" * x) ^ env "m") * he

private theorem sinh_fractions_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "c" ∨ s = "x" then 0 else if s = "f" then 2 else 1
    let r := rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp [rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReductionRealFractions,
    rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, RealPowerIsDefined]

end OSR.Rubi
