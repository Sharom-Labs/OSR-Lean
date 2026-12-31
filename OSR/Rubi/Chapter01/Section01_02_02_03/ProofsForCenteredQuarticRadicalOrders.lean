module

public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsForSharedQuarticRadicalDivisors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Raise the order in the zero-intercept quartic radical chart

For `d=0`, differentiating `x A^q sqrt(Q)` yields a constant term
`(1+2q)a` times the source, plus a remainder divisible by `x²`.
Move the `x²` into the order of `A=e*x²` instead of dividing by `d`.
The original result applies when its divisor is nonzero; the shared
factor chart handles the remaining case `a=0` with a moving base.
-/

namespace OSR.Toolkit.QuarticRadicalSharedFactor

open OSR.Calculus OSR.FractionalPower

abbrev order := add (z 1) (mul (z 2) q)
abbrev coefficient := mul order a
abbrev remainder (full : Bool) :=
  if full then add (mul (add (z 2) (mul (z 2) q)) b) (mul (mul (add (z 3) (mul (z 2) q)) c) x₂)
  else mul (mul (add (z 3) (mul (z 2) q)) c) x₂
abbrev centerTests := [Condition.eq d (z 0), .ne e (z 0), .ne a (z 0), .ne order (z 0)]
abbrev centerResult (full : Bool) := mul (inv coefficient) (add (mul (mul x (.pow binomialExpr q)) (root (quarticExpr full)))
  (neg (mul (inv e) (v "I1"))))
abbrev centerResidual (full : Bool) := mul (mul raised (inv (root (quarticExpr full)))) (remainder full)

end OSR.Toolkit.QuarticRadicalSharedFactor

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.QuarticRadicalSharedFactor

/-- Raise the order when the written reduction loses its constant term divisor. -/
def rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction with
    id := rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.id ++ "AtZeroIntercept"
    conditions := centerTests
    result := centerResult true
    integrals := [("I1", centerResidual true)] }

private theorem center_true_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" centerTests (source true) (centerResult true) [("I1", centerResidual true)] := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept) rfl (by decide) fun env tcs t ht => ?_
  simp only [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept, centerTests, centerResult, centerResidual, source, raised,
    coefficient, order, remainder, binomialExpr, quarticExpr, x₂, root, inv, squareExpr, neg, mul, add, x, a, b, c, d, e, q, v, z,
    ite_true, ite_false, Bool.false_eq_true] at tcs ht ⊢
  read_rule at tcs ht ⊢
  simp only [IsDifferentiableTerm, zpow_neg_one, Int.cast_neg, Int.cast_one, mul_one, one_mul,
    true_and, and_true, Int.reduceLT, forall_const] at tcs ht ⊢
  obtain ⟨hd, he, ha, ho⟩ := tcs
  simp only [exprValue, assignmentWithIntegrals, String.reduceEq, List.map_cons, List.map_nil, Function.update_self,
    Function.update, ite_false, ite_true, dite_true, dite_false, hd, zero_add, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, zpow_ofNat, zpow_neg_one, mul_one, one_mul] at ht ⊢
  obtain ⟨hP, hQ, hS⟩ := ht
  let A₀ := env "e"*t^2
  let Q₀ := env "a"+env "b"*t^2+env "c"*t^4
  let X := P.pow A₀ (env "q")
  let S := I.root Q₀ 2
  have hUp := L.shift 1 1 hP (v := A₀) (e := env "q"+1) (r := X*A₀) rfl (by push_cast; ring) (by simp [X, A₀])
  have hDown := L.shift 1 (-1) hP (v := A₀) (e := env "q" + -1) (r := X*A₀⁻¹) rfl (by push_cast; ring) (by simp [X, A₀])
  simp only [A₀, X] at hUp hDown
  have hA := L.pow.ne_zero _ _ hP
  have hQN := L.ne_zero_of_root_ne_zero hQ hS
  have hT := mul_ne_zero ho ha
  have hS2 : S^2 = Q₀ := by
    simpa [S, Q₀] using L.root_sq _ hQ
  simp only [hUp.2, hDown.2, hUp.1, hDown.1, hQ, hP, hS, hQN, hA, hT, he, true_and, and_true]
  refine ⟨by tauto, by tauto, ?_⟩
  have ht0 : t ≠ 0 := fun hz => hA (by simp [hz])
  dsimp only [X, S, A₀, Q₀] at hS2 ⊢
  generalize env "a" = a₀ at *
  generalize I.root (a₀+env "b"*t^2+env "c"*t^4) 2 = s₀ at *
  have hsolve : a₀ = s₀^2 - (env "b")*t^2 - env "c"*t^4 := by linear_combination -hS2
  field_simp [hT, hA, hS, hQN, he, ht0]
  rw [hsolve]
  ring_nf
  field_simp [hS]
  ring

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept_holds_real : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (center_true_holds InterpretationLaws.real)

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept_holds_complex : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (center_true_holds InterpretationLaws.complex)

/-- Raise the order when the written reduction loses its constant term divisor. -/
def rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction with
    id := rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.id ++ "AtZeroIntercept"
    conditions := centerTests
    result := centerResult false
    integrals := [("I1", centerResidual false)] }

private theorem center_false_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" centerTests (source false) (centerResult false) [("I1", centerResidual false)] := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept) rfl (by decide) fun env tcs t ht => ?_
  simp only [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept, centerTests, centerResult, centerResidual, source, raised,
    coefficient, order, remainder, binomialExpr, quarticExpr, x₂, root, inv, squareExpr, neg, mul, add, x, a, b, c, d, e, q, v, z,
    ite_true, ite_false, Bool.false_eq_true] at tcs ht ⊢
  read_rule at tcs ht ⊢
  simp only [IsDifferentiableTerm, zpow_neg_one, Int.cast_neg, Int.cast_one, mul_one, one_mul,
    true_and, and_true, Int.reduceLT, forall_const] at tcs ht ⊢
  obtain ⟨hd, he, ha, ho⟩ := tcs
  simp only [exprValue, assignmentWithIntegrals, String.reduceEq, List.map_cons, List.map_nil, Function.update_self,
    Function.update, ite_false, ite_true, dite_true, dite_false, hd, zero_add, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, zpow_ofNat, zpow_neg_one, mul_one, one_mul] at ht ⊢
  obtain ⟨hP, hQ, hS⟩ := ht
  let A₀ := env "e"*t^2
  let Q₀ := env "a"+env "c"*t^4
  let X := P.pow A₀ (env "q")
  let S := I.root Q₀ 2
  have hUp := L.shift 1 1 hP (v := A₀) (e := env "q"+1) (r := X*A₀) rfl (by push_cast; ring) (by simp [X, A₀])
  have hDown := L.shift 1 (-1) hP (v := A₀) (e := env "q" + -1) (r := X*A₀⁻¹) rfl (by push_cast; ring) (by simp [X, A₀])
  simp only [A₀, X] at hUp hDown
  have hA := L.pow.ne_zero _ _ hP
  have hQN := L.ne_zero_of_root_ne_zero hQ hS
  have hT := mul_ne_zero ho ha
  have hS2 : S^2 = Q₀ := by
    simpa [S, Q₀] using L.root_sq _ hQ
  simp only [hUp.2, hDown.2, hUp.1, hDown.1, hQ, hP, hS, hQN, hA, hT, he, true_and, and_true]
  refine ⟨by tauto, by tauto, ?_⟩
  have ht0 : t ≠ 0 := fun hz => hA (by simp [hz])
  dsimp only [X, S, A₀, Q₀] at hS2 ⊢
  generalize env "a" = a₀ at *
  generalize I.root (a₀+env "c"*t^4) 2 = s₀ at *
  have hsolve : a₀ = s₀^2 - (0)*t^2 - env "c"*t^4 := by linear_combination -hS2
  field_simp [hT, hA, hS, hQN, he, ht0]
  rw [hsolve]
  ring_nf
  field_simp [hS]
  ring

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept_holds_real : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (center_false_holds InterpretationLaws.real)

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept_holds_complex : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (center_false_holds InterpretationLaws.complex)

end OSR.Rubi
