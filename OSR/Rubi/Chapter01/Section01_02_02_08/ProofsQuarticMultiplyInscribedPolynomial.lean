module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_08.StatedRules007To021
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Drop the selection tests in the affine-divisor quartic rewrites -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}


/-- Use the source power domain, without a branch-selection order test. -/
def rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests : CalculusRule := { rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:14"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))] }

noncomputable def rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads : List HeadSemantics := rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads

theorem rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.conditions rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.body rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.result rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, -, h2⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf (natDegree_lt_succ_of_exponent_head_le L hX 2 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, and_true]
  rw [hv]
  have h5 := L.pow.ne_zero _ _ h3
  have p1 := L.shift (e := q + -1 * 1) 1 (-1) h3 rfl (by push_cast; ring) rfl
  refine ⟨⟨p1.1, h4⟩, ?_⟩
  rw [p1.2, zpow_one, zpow_neg_one]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize P.pow (d + e * x) q = X
  generalize I.root _ 2 = Y
  generalize eA : d + e * x = A at *
  field_simp
  subst eA
  ring

theorem rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule011PolynomialTimesLinearPowerOverSqrtQuarticTrinomialRewriting.heads]) _ rfl)⟩


/-- Use the source power domain, without a branch-selection order test. -/
def rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests : CalculusRule := { rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting with
  id := "integration.rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:15"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))] }

noncomputable def rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads : List HeadSemantics := rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads

theorem rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.conditions rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.body rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.result rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, -, h2⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf (natDegree_lt_succ_of_exponent_head_le L hX 2 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, and_true]
  rw [hv]
  have h5 := L.pow.ne_zero _ _ h3
  have p1 := L.shift (e := q + -1 * 1) 1 (-1) h3 rfl (by push_cast; ring) rfl
  refine ⟨⟨p1.1, h4⟩, ?_⟩
  rw [p1.2, zpow_one, zpow_neg_one]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize P.pow (d + e * x) q = X
  generalize I.root _ 2 = Y
  generalize eA : d + e * x = A at *
  field_simp
  subst eA
  ring

theorem rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewritingWithoutSelectionTests.heads, rubi01_02_02_08Rule012PolynomialTimesLinearPowerOverSqrtQuarticBinomialRewriting.heads]) _ rfl)⟩

end OSR.Rubi
