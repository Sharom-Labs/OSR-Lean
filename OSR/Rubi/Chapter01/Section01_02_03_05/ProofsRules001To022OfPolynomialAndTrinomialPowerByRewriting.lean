module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules001To022
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  exact ⟨⟨H5, ⟨H6, H7⟩, H8⟩, rfl⟩

theorem rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_05Rule001PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, rfl⟩, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  exact ⟨⟨H5, ⟨H6, H7⟩, H8⟩, rfl⟩

theorem rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_05Rule022PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- RUBI 1.2.3.5 #20, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202959
  description := "RUBI 1.2.3.5 #20"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#20"

/-- The heads `rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.heads : List HeadSemantics := rubi01_02_03_05Rule019PolynomialOverTrinomialExpansion.heads

theorem rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.body rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.result rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H9 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨H6, ⟨(L.rootDefined_of_nonneg _ Hg1), H7⟩, hn4⟩, H6, ⟨(L.rootDefined_of_nonneg _ Hg1), H7⟩, hn6⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow x n = X1 at *
  generalize I.ext.fn "Pq" [x] = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.heads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.heads, rubi01_02_03_05Rule019PolynomialOverTrinomialExpansion.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.heads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate.heads, rubi01_02_03_05Rule019PolynomialOverTrinomialExpansion.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have r := polynomialQuotient_mul_self_of_constant_coefficient_zero hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  refine ⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (a + b * P.pow x n + c * P.pow x (2 * n)) p * r.2

theorem rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule004PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
