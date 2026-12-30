module

public import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsThreeQuadraticReductionsAtCoincidence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Remove fixed determinant divisors from quadratics in a common monomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace ThreeQuadraticOrderRaising

def xSquared : Expr := .pow (.var "x") (.int 2)
def quadratic (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) xSquared)
def firstQuadratic : Expr := quadratic "a" "b"
def secondQuadratic : Expr := quadratic "c" "d"
def thirdQuadratic : Expr := quadratic "e" "f"
def invE (e : Expr) : Expr := .pow e (.int (-1))
def roots : Expr := .app2 .mul (.app2 .root secondQuadratic (.int 2)) (.app2 .root thirdQuadratic (.int 2))
def weightedRootReciprocal : Expr := invE (.app2 .mul firstQuadratic roots)
def nextOrder : Expr := .app2 .add (.var "q") (.int 1)
def raisedQuotient : Expr := .app2 .mul (.app2 .mul (.pow secondQuadratic nextOrder) (.pow thirdQuadratic (.var "r"))) (invE firstQuadratic)
def orderScale : Expr := invE (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) nextOrder)
def powerSlope : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.var "r") (.var "f")) (invE thirdQuadratic)) (.app2 .mul (.var "b") (invE firstQuadratic))
def rootSlope : Expr := .app2 .add (.app2 .mul (.var "d") (invE secondQuadratic)) (.app2 .mul (.var "f") (invE thirdQuadratic))
def aScale : Expr := invE (.app2 .mul (.int 2) (.var "a"))

end ThreeQuadraticOrderRaising

open ThreeQuadraticOrderRaising

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Split the first reciprocal into its constant and quadratic-numerator terms. -/
def rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal : CalculusRule :=
  {rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted with
    id := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted.id ++ "BySplittingReciprocal"
    result := (.app2 .mul (invE (.var "a")) (.app2 .sub (.var "I1") (.app2 .mul (.var "b") (.var "I2"))))
    integrals := [("I1", invE roots), ("I2", .app2 .mul xSquared weightedRootReciprocal)]
    conditions := [.ne (.var "a") (.int 0)] }

private theorem holds_16_from_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal.conditions rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal.body
      rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal.result rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal,
    rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion,
    xSquared, quadratic, firstQuadratic, secondQuadratic, thirdQuadratic, invE, roots, weightedRootReciprocal,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨hB, hC⟩, hprod⟩ := hF
  have hA := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1
  have hU := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).2
  have hV := (mul_ne_zero_iff.mp hprod).2
  refine ⟨⟨⟨⟨hB, hC⟩, mul_ne_zero hU hV⟩, ⟨hB, hC⟩, mul_ne_zero hA (mul_ne_zero hU hV)⟩, hc, ?_⟩
  generalize ht : a + b * x ^ 2 = t at *
  field_simp [hc, hA, hU, hV]
  subst t
  ring

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal_holds_real :
    rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal.HoldsForAllExponents .real :=
  holds_16_from_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal_holds_complex :
    rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrintedBySplittingReciprocal.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| holds_16_from_laws InterpretationLaws.complex

/-- Raise q by differentiating x times the raised quotient. -/
def rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder : CalculusRule :=
  {rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted.id ++ "ByRaisingQuadraticOrder"
    result := (.app2 .add (.app2 .mul orderScale (.app2 .mul (.var "x") raisedQuotient)) (.var "I1"))
    integrals := [("I1", .app2 .mul (.app2 .mul (.int (-1)) orderScale) (.app2 .mul raisedQuotient
      (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.app2 .mul (.app2 .mul (.int 2) xSquared) powerSlope))))]
    conditions := [.ne (.var "c") (.int 0), .ne nextOrder (.int 0)] }

private theorem holds_25_from_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.conditions rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.body
      rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.result rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder,
    rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion,
    xSquared, quadratic, firstQuadratic, secondQuadratic, thirdQuadratic, invE, nextOrder, raisedQuotient, orderScale, powerSlope,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  generalize env "q" = q, env "r" = r at *
  obtain ⟨hc, hq⟩ := hc
  obtain ⟨⟨hB, hC⟩, hA⟩ := hF
  have ho := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d * x ^ 2)) 1 1 hB rfl
    (by push_cast; ring) (by simp)
  have hd := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d * x ^ 2) q) 1 0 hB rfl
    (by push_cast; ring) (by simp)
  have he := L.shift (v := e + f * x ^ 2) (e := r + -1) (r := P.pow (e + f * x ^ 2) r * (e + f * x ^ 2)⁻¹) 1 (-1) hC rfl
    (by push_cast; ring) (by simp)
  have hE := L.pow.ne_zero _ _ hC
  have hden : -2 * c * (q + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) hq
  simp only [ho, hd, he, hC, hE, hA, hden, true_and, and_self, not_false_eq_true]
  generalize ht : a + b * x ^ 2 = t at *
  field_simp [hA, hE, hc, hq]
  subst t
  ring

theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder_holds_real :
    rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.HoldsForAllExponents .real :=
  holds_25_from_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder_holds_complex :
    rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| holds_25_from_laws InterpretationLaws.complex

/-- Raise q by differentiating x times the raised quotient. -/
def rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder : CalculusRule :=
  {rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted.id ++ "ByRaisingQuadraticOrder"
    result := (.app2 .add (.app2 .mul orderScale (.app2 .mul (.var "x") raisedQuotient)) (.var "I1"))
    integrals := [("I1", .app2 .mul (.app2 .mul (.int (-1)) orderScale) (.app2 .mul raisedQuotient
      (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.app2 .mul (.app2 .mul (.int 2) xSquared) powerSlope))))]
    conditions := [.ne (.var "c") (.int 0), .ne nextOrder (.int 0)] }

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder_holds_real :
    rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.HoldsForAllExponents .real :=
  holds_25_from_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder_holds_complex :
    rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrintedByRaisingQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| holds_25_from_laws InterpretationLaws.complex

/-- Lower the denominator order by differentiating x times the product with a simple pole. -/
def rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder : CalculusRule :=
  {rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted with
    id := rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted.id ++ "ByLoweringPoleOrder"
    result := (.app2 .add (.app2 .mul aScale (.app2 .mul (.var "x") weightedRootReciprocal)) (.var "I1"))
    integrals := [("I1", .app2 .mul (.app2 .mul aScale weightedRootReciprocal) (.app2 .add (.int 1) (.app2 .mul xSquared rootSlope)))]
    conditions := [.ne (.var "a") (.int 0)] }

private theorem holds_30_from_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder.conditions rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder.body
      rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder.result rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder,
    rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction,
    xSquared, quadratic, firstQuadratic, secondQuadratic, thirdQuadratic, invE, roots, weightedRootReciprocal, rootSlope, aScale,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨hB, hC⟩, hprod⟩ := hF
  have hA := pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1
  have hU := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).2
  have hV := (mul_ne_zero_iff.mp hprod).2
  have hB0 := L.ne_zero_of_root_ne_zero hB hU
  have hC0 := L.ne_zero_of_root_ne_zero hC hV
  have hh : (2 : 𝕜) * a ≠ 0 := mul_ne_zero (by norm_num) hc
  simp only [hB, hC, hB0, hC0, hh, mul_ne_zero_iff, true_and, and_self, not_false_eq_true, implies_true]
  generalize ht : a + b * x ^ 2 = t at *
  field_simp [hA, hU, hV, hB0, hC0, hc]
  subst t
  ring
  simpa only [mul_comm (x ^ 2) d, add_comm (d * x ^ 2) c,
    mul_comm (x ^ 2) f, add_comm (f * x ^ 2) e, hA, hU, hV, and_true] using And.intro ⟨hA, hU, hV⟩ ⟨hA, hU, hV⟩


theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder_holds_real :
    rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder.HoldsForAllExponents .real :=
  holds_30_from_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder_holds_complex :
    rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrintedByLoweringPoleOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| holds_30_from_laws InterpretationLaws.complex

end OSR.Rubi
