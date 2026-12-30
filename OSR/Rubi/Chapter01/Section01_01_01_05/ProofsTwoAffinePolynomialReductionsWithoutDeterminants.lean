module

public import OSR.Rubi.Chapter01.Section01_01_01_05.ProofsTwoAffinePolynomialReductionsAtCoincidence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Raise the first order without dividing by an affine determinant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace TwoAffinePolynomialOrderRaising

def linear (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

def affineA : Expr := linear "a" "b"
def affineB : Expr := linear "c" "d"

def polynomial : Expr := .fn "Px" (.args [.var "x"])

def remainder : Expr := .bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [polynomial, affineA]) (.args [.var "x"])
def quotient : Expr := .bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [polynomial, affineA]) (.args [.var "x"])

def nextOrder : Expr := .app2 .add (.var "m") (.int 1)

def weight : Expr := .app2 .mul remainder (.pow (.app2 .mul (.var "b") nextOrder) (.int (-1)))

def raisedProduct : Expr :=
  .app2 .mul (.pow affineA nextOrder) (.pow affineB (.var "n"))

def logarithmicSlope : Expr :=
  .app2 .mul (.app2 .mul (.var "n") (.var "d")) (.pow affineB (.int (-1)))

end TwoAffinePolynomialOrderRaising

open TwoAffinePolynomialOrderRaising

/-- Split the polynomial by the first affine base before raising its order. -/
def rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted with
    id := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := .app2 .add (.app2 .mul weight raisedProduct) (.var "I1")
    integrals := [("I1", .app2 .mul raisedProduct
      (.app2 .add quotient (.app2 .mul (.int (-1)) (.app2 .mul weight logarithmicSlope))))]
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [polynomial]) (.args []),
      .ne nextOrder (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads : List HeadSemantics := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.conditions rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.body rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.result rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction, affineA, affineB, linear, polynomial, remainder, quotient,
    nextOrder, weight, raisedProduct, logarithmicSlope, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨hSome, h1⟩, hm, hb⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * ((a + b * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp)
  have p2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp)
  have hB : c + d * x ≠ 0 := H2n
  have p3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d * x)⁻¹)
    1 (-1) H2 (by ring) (by push_cast; ring) (by simp)
  simp only [hq, hr, hv x, hSome, p3, p1, p2, H2, hm, hb, hB, mul_ne_zero_iff,
    true_and, and_self, ne_eq, not_false_eq_true, implies_true, iff_self]
  generalize P.pow (a + b * x) m = aP, P.pow (c + d * x) n = bP, q x = Q
  field_simp [hm, hb, hB]
  ring

theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder],
    fun E hE => rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder],
    fun E hE => rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

/-- The same determinant-free reduction applies to the corresponding rule-list entry. -/
def rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted with
    id := rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.result
    integrals := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.integrals
    conditions := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.conditions }

noncomputable def rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads : List HeadSemantics := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads

theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real :
    rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads .real :=
  rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real

theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex :
    rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads .complex :=
  rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex

/-- The same determinant-free reduction applies to the corresponding rule-list entry. -/
def rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted with
    id := rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.result
    integrals := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.integrals
    conditions := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.conditions }

noncomputable def rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads : List HeadSemantics := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads

theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real :
    rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads .real :=
  rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real

theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex :
    rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads .complex :=
  rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex

end OSR.Rubi
