module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules001To027ByExpansion
import Mathlib.Tactic.TypeStar

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules001To027ByExpansion public import OSR.FractionalPower.WithExt
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

/-! # Centered expressions and parameter identities for the linear-weighted nested root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "original" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm
local notation "copyRule" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03

def nestedLinearSample {K : Type*} [Field K] (s : String) : K :=
  if s = "a" then 8 else if s = "b" then 10 else if s = "c" then 3 else
    if s = "d" then 3 else if s = "e" then 2 else 1

def linAExpr : Expr := Expr.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .div (.app2 .mul (.var "e") (.var "g")) (.var "h")))
def linBExpr : Expr := Expr.app2 .mul (.pow (.var "f") (.int 2)) (.var "c")

def nestedLinearResult : Expr :=
  let M := Expr.app2 .mul; let P := Expr.app2 .add; let J := Expr.app2 .div
  let S := fun u => Expr.pow u (.int 2)
  let E := Expr.var "e"
  let z := P (.var "x") (J (.var "g") (.var "h"))
  let R := Expr.app2 .root (P (P (.var "d") (M E (.var "x"))) (M (.var "f")
    (.app2 .root (P (P (.var "a") (M (.var "b") (.var "x"))) (M (.var "c") (S (.var "x")))) (.int 2)))) (.int 2)
  let W := P (P (M (M (.int 3) (S linBExpr)) (S z)) (M (M (M linAExpr linBExpr) E) z))
    (M (M (.int 2) (S linAExpr)) (P linBExpr (M (.int (-2)) (S E))))
  let Y := M (M (M (P linBExpr (M (.int (-1)) (S E))) linAExpr) z)
    (P (M linBExpr z) (M (M (.int (-4)) linAExpr) E))
  M (.var "h") (M (J (.int 2) (M (.int 15) (S linBExpr))) (P (M R W) (J Y R)))

def nestedLinearOrdinary (r : CalculusRule) : CalculusRule :=
  { r with id := r.id ++ "CenteredNondegenerate"
           conditions := r.conditions ++ [.ne linBExpr (.pow (.var "e") (.int 2))]
           result := nestedLinearResult }

def nestedLinearSquareResult : Expr :=
  let M := Expr.app2 .mul; let P := Expr.app2 .add; let J := Expr.app2 .div
  let S := fun u => Expr.pow u (.int 2)
  let E := Expr.var "e"
  let R := Expr.app2 .root (P (P (.var "d") (M E (.var "x"))) (M (.var "f")
    (.app2 .root (P (P (.var "a") (M (.var "b") (.var "x"))) (M (.var "c") (S (.var "x")))) (.int 2)))) (.int 2)
  M (.var "h") (J (M (.pow R (.int 3)) (P (M (.int 3) (S R)) (M (.int (-10)) linAExpr)))
    (M (.int 30) (S E)))

def nestedLinearSquare (r : CalculusRule) : CalculusRule :=
  { r with id := r.id ++ "CenteredPerfectSquare"
           conditions := r.conditions ++ [.eq linBExpr (.pow (.var "e") (.int 2))]
           result := nestedLinearSquareResult }

def linA {K : Type*} [Field K] (v : String → K) : K := v "d" - v "e" * v "g" / v "h"
def linB {K : Type*} [Field K] (v : String → K) : K := v "f" ^ 2 * v "c"
def linZ {K : Type*} [Field K] (v : String → K) (x : K) : K := x + v "g" / v "h"
def linQ {K : Type*} [Field K] (v : String → K) (x : K) : K := v "a" + v "b" * x + v "c" * x ^ 2

theorem lin_square {K : Type*} [Field K] {v : String → K} (hh : v "h" ≠ 0)
    (hm : (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
      (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2))
    (hm' : 2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
      (2 * v "c" * v "g" - v "b" * v "h")) (x : K) :
    v "f" ^ 2 * linQ v x = linA v ^ 2 + 2 * linA v * v "e" * linZ v x + linB v * linZ v x ^ 2 := by
  unfold linQ linA linZ linB
  field_simp
  linear_combination -hm + (v "h" * x + v "g") * hm'

def linSquareSample {F : Type*} [Field F] (s : String) : F :=
  if s = "a" then 9 else if s = "b" then 12 else if s = "c" then 4 else
    if s = "d" then 3 else if s = "e" then 2 else 1

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare : CalculusRule :=
  nestedLinearSquare original

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare : CalculusRule :=
  nestedLinearSquare copyRule

end OSR.Rubi
