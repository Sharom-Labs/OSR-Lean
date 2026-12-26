module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules010To018
public import OSR.Toolkit.PalindromicQuartic
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Reading both palindromic quartic rules in the same coefficient convention -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def palindromicRule (positive : Bool) : CalculusRule :=
  if positive then rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm
  else rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm

def palindromicK {K : Type*} [Ring K] (v : String → K) : K := 2 * v "a" - v "c"

def palindromicKExpr : Expr := .app2 .sub (.app2 .mul (.int 2) (.var "a")) (.var "c")

def palindromicDeltaExpr : Expr := .app2 .add (.pow (.var "b") (.int 2))
  (.app2 .mul (.app2 .mul (.int 4) (.var "a")) palindromicKExpr)

def palindromicQExpr : Expr := .app2 .add (.app2 .mul (.var "a") (.app2 .add (.int 1) (.pow (.var "x") (.int 2))))
  (.app2 .mul (.var "b") (.var "x"))

def palindromicWExpr : Expr := .app2 .add
  (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.int 1) (.pow (.var "x") (.int 2))))
  (.app2 .mul (.var "b") (.var "x"))

def palindromicRootExpr : Expr := .app2 .root
  (.app2 .sub (.app2 .mul palindromicQExpr (.app2 .add (.int 1) (.pow (.var "x") (.int 2))))
    (.app2 .mul palindromicKExpr (.pow (.var "x") (.int 2)))) (.int 2)

def palindromicSExpr : Expr := .app2 .div
  (.app2 .add (.app2 .mul (.var "b") palindromicQExpr)
    (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) palindromicKExpr) (.var "x")))
  (.app2 .mul (.app2 .mul (.int 2) (.var "a")) palindromicRootExpr)

def palindromicRExpr (positive : Bool) : Expr :=
  let z := .app2 .mul (.pow (.var "a") (.int 2)) palindromicKExpr
  .app2 .div (.app2 .root (if positive then z else .app1 .neg z) (.int 2)) (.var "a")

def palindromicDeltaCondition (square : Bool) : Condition :=
  if square then .eq palindromicDeltaExpr (.int 0) else .ne palindromicDeltaExpr (.int 0)

section Read

variable {K : Type} [NontriviallyNormedField K]

private def palindromicLiteral : Condition → Bool
  | .eq a b | .ne a b | .gt a b => hasOnlyIntegerLiteralExponents a && hasOnlyIntegerLiteralExponents b
  | _ => false

private theorem palindromic_condition_read (I : FieldInterpretation K) {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (v : String → K) (c : Condition)
    (h : palindromicLiteral c = true) : ConditionHoldsWithPowers I P v c ↔ c.Holds I v := by
  cases c <;> simp only [palindromicLiteral, Bool.and_eq_true, Bool.false_eq_true] at h
  all_goals
    obtain ⟨ha, hb⟩ := h
    obtain ⟨⟨va, -⟩, da, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L v ha
    obtain ⟨⟨vb, -⟩, db, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L v hb
    simp only [ConditionHoldsWithPowers, Condition.Holds, va, vb, da, db]

theorem palindromic_delta_condition (I : FieldInterpretation K) {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (square : Bool) (v : String → K) :
    ConditionHoldsWithPowers I P v (palindromicDeltaCondition square) ↔
      if square then palindromicDelta (v "a") (v "b") (palindromicK v) = 0
      else palindromicDelta (v "a") (v "b") (palindromicK v) ≠ 0 := by
  have h : palindromicLiteral (palindromicDeltaCondition square) = true := by cases square <;> rfl
  rw [palindromic_condition_read I L v _ h]
  cases square <;> simp [palindromicDeltaCondition, palindromicDeltaExpr, palindromicKExpr,
    palindromicDelta, palindromicK, Condition.Holds, Defined, eval, toInt_two I, zpow_natCast]

theorem palindromic_read_conditions (I : FieldInterpretation K) {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (positive : Bool) (v : String → K)
    (hc : ∀ c ∈ (palindromicRule positive).conditions, ConditionHoldsWithPowers I P v c) :
    let D := v "a" ^ 2 * palindromicK v
    v "a" ≠ 0 ∧ v "b" ≠ 0 ∧ v "d" ≠ 0 ∧ v "f" ≠ 0 ∧
    v "e" = v "d" * v "b" / v "a" ∧ v "g" = -v "f" ∧ (if positive then I.lt 0 D else I.lt D 0) := by
  have hLit : ∀ c ∈ (palindromicRule positive).conditions, palindromicLiteral c = true := by
    cases positive <;> decide
  have h := fun c m => (palindromic_condition_read I L v c (hLit c m)).1 (hc c m)
  cases positive <;> simp [palindromicRule,
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm, Condition.Holds,
    Defined, eval, toInt_two I, zpow_natCast, palindromicK, sub_eq_add_neg] at h ⊢ <;>
    obtain ⟨h₁, h₂, hD, hf, _, hd, _, ha, hb, _⟩ := h <;>
    refine ⟨ha, hb, hd, hf, (eq_div_iff ha).2 ?_, ?_, hD⟩ <;>
    first | linear_combination -h₁ | linear_combination h₂

theorem palindromic_read_body (I : FieldInterpretation K) {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (positive : Bool) (v : String → K) (x : K)
    (ha : v "a" ≠ 0) (hd : v "d" ≠ 0) (he : v "e" = v "d" * v "b" / v "a") (hg : v "g" = -v "f") :
    let k := palindromicK v
    let poly := palindromicP (v "a") (v "b") k x
    let r := I.root poly 2
    let Q := palindromicQ (v "a") (v "b") x
    let w := Function.update v "x" x
    (DefinedWithPowers I P w (palindromicRule positive).body ↔ I.rootDefined poly 2 ∧ Q ≠ 0 ∧ r ≠ 0) ∧
      evalWithPowers I P w (palindromicRule positive).body =
        (v "f" / v "d") * (v "a" * (1 - x ^ 2) / (Q * r)) := by
  have hl : hasOnlyIntegerLiteralExponents (palindromicRule positive).body = true := by cases positive <;> rfl
  have h := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L
    (Function.update v "x" x) hl
  have h2 := toInt_two I
  have h3 : I.toInt? (3 : K) = some 3 := (I.toInt?_eq _ _).mpr (by norm_num)
  have h4 : I.toInt? (4 : K) = some 4 := (I.toInt?_eq _ _).mpr (by norm_num)
  have hpoly : v "a" + v "b" * x + v "c" * x ^ 2 + v "b" * x ^ 3 + v "a" * x ^ 4 =
      palindromicP (v "a") (v "b") (palindromicK v) x := by unfold palindromicP palindromicQ palindromicK; ring
  have hden : v "d" + v "e" * x + v "d" * x ^ 2 = v "d" / v "a" * palindromicQ (v "a") (v "b") x := by
    rw [he, palindromicQ]
    field_simp
    ring
  dsimp only
  rw [h.1.1, h.2.1]
  cases positive <;>
    simp [palindromicRule, rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
      rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm, Defined, eval,
      h2, h3, h4, toInt_neg_one I, zpow_natCast, hpoly, hden, hg, ha, hd, div_eq_mul_inv] <;> ring

end Read

end OSR.Rubi
