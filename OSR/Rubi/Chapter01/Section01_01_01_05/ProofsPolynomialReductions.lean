module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_05.StatedRules001To007AndUnreleasedRules006To008AndVersion4_16Rules004To005
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.1.5: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.conditions rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.body rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.result rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  have p1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * ((a + b * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1 at *
  generalize q x = Q at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.conditions rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.body rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.result rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  have p1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * ((a + b * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1 at *
  generalize q x = Q at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.conditions rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.body rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.result rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hdf
  have p1 := L.shift (v := a + b * x) (e := m + (N : 𝕜)) (r := P.pow (a + b * x) m * ((a + b * x) ^ (N : ℤ))) (1) ((N : ℤ) + (0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + (N : 𝕜) + -1) (r := P.pow (a + b * x) m * ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := b) (e := (N : 𝕜)) (r := ((b) ^ (N : ℤ))) ((N : ℤ) + (0)) c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2 (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜)) (r := ((a + b * x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜) + -1) (r := ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜) + -1 * 1) (r := ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜) + -1 * 1 + -1) (r := ((a + b * x) ^ (N : ℤ) * ((a + b * x) ^ 2)⁻¹)) ((N : ℤ) + (-2)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (N : ℤ) H1n
  have z1 := zpow_ne_zero (N : ℤ) c2
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, z0, z1, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1 at *
  generalize (a + b * x) ^ (N : ℤ) = Z0, (b) ^ (N : ℤ) = Z1, I.ext.fn "Px" [x] = Q at *
  generalize eD0 : P.pow b (N : 𝕜) = D0 at *
  generalize eD1 : m + n + (N : 𝕜) + 1 = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_01_05Rule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.conditions rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.body rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.result rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  have p1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * ((a + b * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1 at *
  generalize q x = Q at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.conditions rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.body rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.result rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hdf
  have p1 := L.shift (v := a + b * x) (e := m + (N : 𝕜)) (r := P.pow (a + b * x) m * ((a + b * x) ^ (N : ℤ))) (1) ((N : ℤ) + (0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + (N : 𝕜) + -1) (r := P.pow (a + b * x) m * ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := b) (e := (N : 𝕜)) (r := ((b) ^ (N : ℤ))) ((N : ℤ) + (0)) c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2 (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜)) (r := ((a + b * x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜) + -1) (r := ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜) + -1 * 1) (r := ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (N : 𝕜) + -1 * 1 + -1) (r := ((a + b * x) ^ (N : ℤ) * ((a + b * x) ^ 2)⁻¹)) ((N : ℤ) + (-2)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (N : ℤ) H1n
  have z1 := zpow_ne_zero (N : ℤ) c2
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, z0, z1, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1 at *
  generalize (a + b * x) ^ (N : ℤ) = Z0, (b) ^ (N : ℤ) = Z1, I.ext.fn "Px" [x] = Q at *
  generalize eD0 : P.pow b (N : 𝕜) = D0 at *
  generalize eD1 : m + n + (N : 𝕜) + 1 = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

theorem rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_01_05UnreleasedRule008PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)⟩

end OSR.Rubi
