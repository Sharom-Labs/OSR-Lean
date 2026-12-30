module

public import OSR.Rubi.Chapter01.Section01_01_01_06.ProofsPolynomialReductionsAtCoincidentAffines
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Raise the first order without dividing by an affine determinant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace PolynomialAffineOrderRaising

def linear (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

def affineA : Expr := linear "a" "b"
def affineB : Expr := linear "c" "d"
def affineC : Expr := linear "e" "f"

def polynomial : Expr := .fn "Px" (.args [.var "x"])

def remainder : Expr := .bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [polynomial, affineA]) (.args [.var "x"])
def quotient : Expr := .bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [polynomial, affineA]) (.args [.var "x"])

def nextOrder : Expr := .app2 .add (.var "m") (.int 1)

def weight : Expr := .app2 .mul remainder (.pow (.app2 .mul (.var "b") nextOrder) (.int (-1)))

def raisedProduct : Expr :=
  .app2 .mul (.app2 .mul (.pow affineA nextOrder) (.pow affineB (.var "n"))) (.pow affineC (.var "p"))

def logarithmicSlope : Expr :=
  .app2 .add (.app2 .mul (.app2 .mul (.var "n") (.var "d")) (.pow affineB (.int (-1))))
    (.app2 .mul (.app2 .mul (.var "p") (.var "f")) (.pow affineC (.int (-1))))

end PolynomialAffineOrderRaising

open PolynomialAffineOrderRaising

/-- Split the polynomial by the first affine base before raising its order. -/
def rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted with
    id := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := .app2 .add (.app2 .mul weight raisedProduct) (.var "I1")
    integrals := [("I1", .app2 .mul raisedProduct
      (.app2 .add quotient (.app2 .mul (.int (-1)) (.app2 .mul weight logarithmicSlope))))]
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [polynomial]) (.args []),
      .ne nextOrder (.int 0), .ne (.var "b") (.int 0)] }

def rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads : List HeadSemantics := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.conditions rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.body rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.result rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction, affineA, affineB, affineC, linear, polynomial, remainder, quotient,
    nextOrder, weight, raisedProduct, logarithmicSlope, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨⟨hSome, h1⟩, hm, hb⟩ := hc
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have H3n := L.pow.ne_zero _ _ H3
  have hf := (hP _ _).1 h1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * ((a + b * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp)
  have p2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp)
  have hB : c + d * x ≠ 0 := H2n
  have hC : e + f * x ≠ 0 := H3n
  have p3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d * x)⁻¹)
    1 (-1) H2 (by ring) (by push_cast; ring) (by simp)
  have p4 := L.shift (v := e + f * x) (e := p + -1) (r := P.pow (e + f * x) p * (e + f * x)⁻¹)
    1 (-1) H3 (by ring) (by push_cast; ring) (by simp)
  simp only [hq, hr, hv x, hSome, p3, p4, p1, p2, H2, H3, hm, hb, hB, hC, mul_ne_zero_iff,
    true_and, and_self, ne_eq, not_false_eq_true, implies_true, iff_self]
  generalize P.pow (a + b * x) m = aP, P.pow (c + d * x) n = bP,
    P.pow (e + f * x) p = cP, q x = Q
  field_simp [hm, hb, hB, hC]
  ring

theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder],
    fun E hE => rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder],
    fun E hE => rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)⟩

/-- The half-integral case uses the same determinant-free reduction. -/
def rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors : CalculusRule :=
  {rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted with
    id := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.id ++ "WithoutDeterminantDivisors"
    result := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.result
    integrals := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.integrals
    conditions := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.conditions }

def rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads : List HeadSemantics := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads

/-- The same reduction applies to the release's half-integral case over ℝ. -/
theorem rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real :
    rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads .real :=
  rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_real

/-- The same reduction applies to the release's half-integral case over ℂ. -/
theorem rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex :
    rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors.heads .complex :=
  rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrintedWithoutDeterminantDivisors_holds_complex

end OSR.Rubi
