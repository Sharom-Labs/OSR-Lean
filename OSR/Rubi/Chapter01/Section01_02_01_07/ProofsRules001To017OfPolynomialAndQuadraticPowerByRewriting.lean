module

public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedRules001To032
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.1.9 #11, with d ≠ 0. -/
def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))) (.fn "Pq" (.args [(.var "x")]))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 202137
  description := "RUBI 1.2.1.9 #11"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p.m#11"

/-- The heads `rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.heads : List HeadSemantics := rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨-, H1, hq1, ⟨k1, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
          * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = ((b * e - c * d + c * e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H2)
  have hp3 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (b * e - c * d + c * e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp2.1, ⟨H7, H2⟩, hp3.1⟩, H9⟩, ?_⟩
  ring

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.heads, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate.heads, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.body rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.result rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => d + e * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C d + .C e * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, q.1⟩⟩, h4⟩, ?_⟩
  linear_combination P.pow (d + e * x) m * P.pow (a + b * x + c * x ^ 2) p * q.2

theorem rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_01_07Rule001LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.body rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.result rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, he, -⟩ := hc
  obtain ⟨⟨hA, -⟩, hT⟩ := hF
  have h3 := L.pow.ne_zero _ _ hA
  have h4 := L.pow.ne_zero _ _ hT
  have h5 : (e * x) * (b + c * x) = e * (b * x + c * x ^ 2) := by ring
  have h6 : b + c * x ≠ 0 := right_ne_zero_of_mul (h5 ▸ mul_ne_zero he h4)
  have h7 : e * ((e * x)⁻¹ * (b * x + c * x ^ 2)) = b + c * x := by
    rw [← mul_assoc, mul_comm (e), mul_assoc, ← h5, inv_mul_cancel_left₀ h3]
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => b + c * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C b + .C c * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h6⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + -1 * 1) 1 (-1) hA rfl (by push_cast; ring) rfl
  have p2 := L.shift (e := p + 1) 1 1 hT rfl (by push_cast; ring) rfl
  rw [p1.2, p2.2, zpow_one, zpow_one, zpow_one, zpow_neg_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, q.1⟩⟩, p2.1⟩, ?_⟩
  linear_combination P.pow (e * x) m * P.pow (b * x + c * x ^ 2) p * (q.2 + I.ext.bind _ _ _ * h7)

theorem rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_01_07Rule008XPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.body rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.result rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, hq, ⟨-, h2⟩, hd, he, -⟩ := hc
  obtain ⟨⟨hA, -⟩, hT⟩ := hF
  have h3 := L.pow.ne_zero _ _ hA
  have h4 := L.pow.ne_zero _ _ hT
  have h5 : (d + e * x) * (a * e + c * d * x) = d * e * (a + b * x + c
      * x ^ 2) := by linear_combination x * hq
  have h6 : a * e + c * d * x ≠ 0 := right_ne_zero_of_mul (h5 ▸ mul_ne_zero (mul_ne_zero hd he) h4)
  have h7 : d * e * ((d + e * x)⁻¹ * (a + b * x + c * x ^ 2)) = a * e + c * d * x := by
    rw [← mul_assoc, mul_comm (d * e), mul_assoc, ← h5, inv_mul_cancel_left₀ h3]
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a * e + c * d * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C (a * e) + .C (c * d) * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x,
        h6⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + -1 * 1) 1 (-1) hA rfl (by push_cast; ring) rfl
  have p2 := L.shift (e := p + 1) 1 1 hT rfl (by push_cast; ring) rfl
  rw [p1.2, p2.2, zpow_one, zpow_one, zpow_one, zpow_neg_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, q.1⟩⟩, p2.1⟩, ?_⟩
  linear_combination P.pow (d + e * x) m * P.pow (a + b * x + c * x ^ 2) p
      * (q.2 + I.ext.bind _ _ _ * h7)

theorem rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_01_07Rule009LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.conditions rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.body rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.result rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  exact ⟨⟨h3, h1, h2⟩, by ring⟩

theorem rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E _ => rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E _ => rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
