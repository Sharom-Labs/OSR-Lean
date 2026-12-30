module

public import OSR.Rubi.Chapter01.Section01_01_01_07.ProofsThreeSquareRootsAsPrintedAtCoincidence
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Determinant-free order raising with three square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace ThreeSquareRootOrderRaising

def affine (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

def order : Expr := .app2 .add (.var "m") (.int 1)

def invSlopeOrder : Expr := .pow (.app2 .mul (.var "b") order) (.int (-1))

def rootProduct : Expr :=
  .app2 .mul (.app2 .mul (.app2 .root (affine "c" "d") (.int 2))
    (.app2 .root (affine "e" "f") (.int 2))) (.app2 .root (affine "g" "h") (.int 2))

def raised : Expr := .app2 .mul (.pow (affine "a" "b") order) (.pow rootProduct (.int (-1)))

def ratio (a b : String) : Expr := .app2 .mul (.var b) (.pow (affine a b) (.int (-1)))

def logarithmicSlope : Expr := .app2 .mul (.pow (.int 2) (.int (-1)))
  (.app2 .add (.app2 .add (ratio "c" "d") (ratio "e" "f")) (ratio "g" "h"))

def linearWeight : Expr := affine "A" "B"

def monomialWeight : Expr := .app2 .mul (.var "C") (.pow (.var "x") (.int 2))

def quadraticWeight : Expr := .app2 .add linearWeight monomialWeight

def binomialWeight : Expr := .app2 .add (.var "A") monomialWeight

def monomialSlope : Expr := .app2 .mul (.app2 .mul (.int 2) (.var "C")) (.var "x")

end ThreeSquareRootOrderRaising

open ThreeSquareRootOrderRaising

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Raise the affine exponent by differentiating the whole weight and leaving the square roots in the denominator. -/
def rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted with
    id := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := .app2 .add (.app2 .mul (.app2 .mul invSlopeOrder raised) linearWeight) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul invSlopeOrder raised)
      (.app2 .sub (.app2 .mul linearWeight logarithmicSlope) (.var "B")))]
    conditions := [.ne (.var "b") (.int 0), .ne order (.int 0)] }

theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.conditions rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.body rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.result rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors,
    rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted,
    rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, affine, order, invSlopeOrder,
    rootProduct, raised, ratio, logarithmicSlope, linearWeight, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "B" = B, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hb, hm⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp)
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp)
  have hr := (mul_ne_zero_iff.mp H14)
  have hq := mul_ne_zero_iff.mp hr.1
  have hB := L.ne_zero_of_root_ne_zero H11 hq.1
  have hC := L.ne_zero_of_root_ne_zero H12 hq.2
  have hD := L.ne_zero_of_root_ne_zero H13 hr.2
  have hden := mul_ne_zero hb hm
  simp only [hp1, hp2, H11, H12, H13, H14, hB, hC, hD, hden, true_and, and_self, not_false_eq_true, implies_true]
  field_simp [hb, hm, hB, hC, hD, hq.1, hq.2, hr.2]
  ring

theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_real :
    rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_complex :
    rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws InterpretationLaws.complex

/-- Raise the affine exponent by differentiating the whole weight and leaving the square roots in the denominator. -/
def rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted with
    id := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := .app2 .add (.app2 .mul (.app2 .mul invSlopeOrder raised) quadraticWeight) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul invSlopeOrder raised)
      (.app2 .sub (.app2 .mul quadraticWeight logarithmicSlope) (.app2 .add (.var "B") monomialSlope)))]
    conditions := [.ne (.var "b") (.int 0), .ne order (.int 0)] }

theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.conditions rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.body rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.result rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors,
    rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted,
    rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, affine, order, invSlopeOrder,
    rootProduct, raised, ratio, logarithmicSlope, linearWeight, monomialWeight, quadraticWeight, monomialSlope,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "B" = B, env "C" = C, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hb, hm⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp)
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp)
  have hr := (mul_ne_zero_iff.mp H14)
  have hq := mul_ne_zero_iff.mp hr.1
  have hB := L.ne_zero_of_root_ne_zero H11 hq.1
  have hC := L.ne_zero_of_root_ne_zero H12 hq.2
  have hD := L.ne_zero_of_root_ne_zero H13 hr.2
  have hden := mul_ne_zero hb hm
  simp only [hp1, hp2, H11, H12, H13, H14, hB, hC, hD, hden, true_and, and_self, not_false_eq_true, implies_true]
  field_simp [hb, hm, hB, hC, hD, hq.1, hq.2, hr.2]
  ring

theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_real :
    rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_complex :
    rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws InterpretationLaws.complex

/-- Raise the affine exponent by differentiating the whole weight and leaving the square roots in the denominator. -/
def rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted with
    id := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := .app2 .add (.app2 .mul (.app2 .mul invSlopeOrder raised) binomialWeight) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul invSlopeOrder raised)
      (.app2 .sub (.app2 .mul binomialWeight logarithmicSlope) (monomialSlope)))]
    conditions := [.ne (.var "b") (.int 0), .ne order (.int 0)] }

theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.conditions rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.body rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.result rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors,
    rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted,
    rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, affine, order,
    invSlopeOrder, rootProduct, raised, ratio, logarithmicSlope, monomialWeight, binomialWeight, monomialSlope,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "C" = C, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hb, hm⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp)
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp)
  have hr := (mul_ne_zero_iff.mp H14)
  have hq := mul_ne_zero_iff.mp hr.1
  have hB := L.ne_zero_of_root_ne_zero H11 hq.1
  have hC := L.ne_zero_of_root_ne_zero H12 hq.2
  have hD := L.ne_zero_of_root_ne_zero H13 hr.2
  have hden := mul_ne_zero hb hm
  simp only [hp1, hp2, H11, H12, H13, H14, hB, hC, hD, hden, true_and, and_self, not_false_eq_true, implies_true]
  field_simp [hb, hm, hB, hC, hD, hq.1, hq.2, hr.2]
  ring

theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_real :
    rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_complex :
    rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
