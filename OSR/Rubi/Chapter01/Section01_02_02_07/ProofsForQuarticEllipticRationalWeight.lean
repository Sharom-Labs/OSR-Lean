module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules005To022AndUnreleasedRules033To034AndVersion4_16Rules009To016
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules013To016AndUnreleasedRules031To032
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch

@[expose] public section
noncomputable section

/-! # Split a rational weight without changing the quartic radical

Divide `A + B*x²` by `d + e*x²` for `e ≠ 0`. When `e = 0`,
pull the constant denominator out and split the numerator instead.
Both reductions retain the literal quartic radical, so neither needs
any sign tests on ratios of coefficients or stationary roots.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace QuarticRationalWeight

abbrev z := Expr.int
abbrev v := Expr.var
abbrev add := Expr.app2 BinaryOperation.add
abbrev mul := Expr.app2 BinaryOperation.mul
abbrev inv (u : Expr) := Expr.pow u (z (-1))
abbrev x2 := Expr.pow (v "x") (z 2)
abbrev x4 := Expr.pow (v "x") (z 4)
abbrev poly (full : Bool) :=
  if full then add (add (v "a") (mul (v "b") x2)) (mul (v "c") x4)
  else add (v "a") (mul (v "c") x4)
abbrev root (full : Bool) := Expr.app2 BinaryOperation.root (poly full) (z 2)
abbrev binom := add (v "d") (mul (v "e") x2)
abbrev divideTest : Condition := .ne (v "e") (z 0)
abbrev constantTest : Condition := .eq (v "e") (z 0)
abbrev dividedResult := mul (inv (v "e"))
  (add (mul (v "B") (v "I1"))
    (mul (add (mul (v "e") (v "A")) (mul (mul (z (-1)) (v "d")) (v "B"))) (v "I2")))
abbrev constantResult := mul (inv (v "d")) (add (mul (v "A") (v "I1")) (mul (v "B") (v "I2")))
abbrev dividedResiduals (full : Bool) : List (String × Expr) :=
  [("I1", inv (root full)), ("I2", inv (mul binom (root full)))]
abbrev constantResiduals (full : Bool) : List (String × Expr) :=
  [("I1", inv (root full)), ("I2", mul x2 (inv (root full)))]

private theorem divide_weight {K : Type} [Field K] {A B d e y W : K}
    (he : e ≠ 0) (h : (d+e*y)*W ≠ 0) :
    (A+B*y)*((d+e*y)*W)⁻¹ = e⁻¹*(B*W⁻¹+(e*A+ -1*d*B)*((d+e*y)*W)⁻¹) := by
  have hD := left_ne_zero_of_mul h
  have hW := right_ne_zero_of_mul h
  generalize hEq : d + e*y = D at hD ⊢
  simp only [mul_inv_rev]
  field_simp [he, hD, hW]
  linear_combination B * hEq

private theorem pull_constant_weight {K : Type} [Field K] {A B d y W : K}
    (h : d*W ≠ 0) : (A+B*y)*(d*W)⁻¹ = d⁻¹*(A*W⁻¹+B*(y*W⁻¹)) := by
  have hd := left_ne_zero_of_mul h
  have hW := right_ne_zero_of_mul h
  field_simp [hd, hW] <;> ring

end QuarticRationalWeight

open QuarticRationalWeight

/-- Reduce only the rational weight, leaving the source expression unchanged. -/
def rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision : CalculusRule :=
  { rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.id ++ "ByRationalWeightDivision"
    shape := .antiderivRec
    conditions := [divideTest]
    result := dividedResult
    integrals := dividedResiduals true
    offCutComplex := [] }

private theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.conditions rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.body rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.result rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, divideTest, dividedResult, dividedResiduals,
    root, poly, binom, v, z, add, mul, inv, x2, x4, Bool.false_eq_true, ite_true, ite_false,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg_one, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  obtain ⟨hR, hNonzero⟩ := hF
  have hW := right_ne_zero_of_mul hNonzero
  exact ⟨by tauto, by tauto, (divide_weight (A := env "A") (B := env "B") hc hNonzero).symm⟩

theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_real : rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .real :=
  rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_complex : rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- Reduce only the rational weight, leaving the source expression unchanged. -/
def rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit : CalculusRule :=
  { rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.id ++ "ByConstantWeightSplit"
    shape := .antiderivRec
    conditions := [constantTest]
    result := constantResult
    integrals := constantResiduals true
    offCutComplex := [] }

private theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit.conditions rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit.body rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit.result rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, constantTest, constantResult, constantResiduals,
    root, poly, binom, v, z, add, mul, inv, x2, x4, Bool.false_eq_true, ite_true, ite_false,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg_one, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  obtain ⟨hR, hNonzero⟩ := hF
  rw [hc, zero_mul, add_zero] at hNonzero ⊢
  have hW := right_ne_zero_of_mul hNonzero
  have hd := left_ne_zero_of_mul hNonzero
  exact ⟨by tauto, by tauto, (pull_constant_weight (A := env "A") (B := env "B") (y := x^2) hNonzero).symm⟩

theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit_holds_real : rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit.HoldsForAllExponents .real :=
  rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit_holds_complex : rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- Reduce only the rational weight, leaving the source expression unchanged. -/
def rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision : CalculusRule :=
  { rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "ByRationalWeightDivision"
    shape := .antiderivRec
    conditions := [divideTest]
    result := dividedResult
    integrals := dividedResiduals false
    offCutComplex := [] }

private theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision.conditions rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision.body rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision.result rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, divideTest, dividedResult, dividedResiduals,
    root, poly, binom, v, z, add, mul, inv, x2, x4, Bool.false_eq_true, ite_true, ite_false,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg_one, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  obtain ⟨hR, hNonzero⟩ := hF
  have hW := right_ne_zero_of_mul hNonzero
  exact ⟨by tauto, by tauto, (divide_weight (A := env "A") (B := env "B") hc hNonzero).symm⟩

theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision_holds_real : rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .real :=
  rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision_holds_complex : rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- Reduce only the rational weight, leaving the source expression unchanged. -/
def rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit : CalculusRule :=
  { rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "ByConstantWeightSplit"
    shape := .antiderivRec
    conditions := [constantTest]
    result := constantResult
    integrals := constantResiduals false
    offCutComplex := [] }

private theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit.conditions rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit.body rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit.result rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, constantTest, constantResult, constantResiduals,
    root, poly, binom, v, z, add, mul, inv, x2, x4, Bool.false_eq_true, ite_true, ite_false,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg_one, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  obtain ⟨hR, hNonzero⟩ := hF
  rw [hc, zero_mul, add_zero] at hNonzero ⊢
  have hW := right_ne_zero_of_mul hNonzero
  have hd := left_ne_zero_of_mul hNonzero
  exact ⟨by tauto, by tauto, (pull_constant_weight (A := env "A") (B := env "B") (y := x^2) hNonzero).symm⟩

theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit_holds_real : rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit.HoldsForAllExponents .real :=
  rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit_holds_complex : rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- Reduce only the rational weight, leaving the source expression unchanged. -/
def rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByRationalWeightDivision : CalculusRule :=
  { rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
    id := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "ByRationalWeightDivision"
    shape := .antiderivRec
    conditions := [divideTest]
    result := dividedResult
    integrals := dividedResiduals false
    offCutComplex := [] }

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByRationalWeightDivision_holds_real :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByRationalWeightDivision.HoldsForAllExponents .real :=
  rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByRationalWeightDivision_holds_complex :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByRationalWeightDivision.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- Reduce only the rational weight, leaving the source expression unchanged. -/
def rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByConstantWeightSplit : CalculusRule :=
  { rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
    id := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "ByConstantWeightSplit"
    shape := .antiderivRec
    conditions := [constantTest]
    result := constantResult
    integrals := constantResiduals false
    offCutComplex := [] }

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByConstantWeightSplit_holds_real :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByConstantWeightSplit.HoldsForAllExponents .real :=
  rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByConstantWeightSplit_holds_complex :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByConstantWeightSplit.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
