module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules015To017
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ConstantRemainder
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.1.7: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.conditions rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.body rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.result rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.integrals := by
  refine L.reduction_holds_const_mul_add_remainder (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q at *
  obtain ⟨s1, h1⟩ := hc
  obtain ⟨⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩, H4⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0 hdf
  refine ⟨r0, fun x hF => ?_⟩
  obtain ⟨⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩, H4⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have p1 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := e + f * x) (e := p + -1) (r := P.pow (e + f * x) p * ((e + f * x))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := g + h * x) (e := q + -1) (r := P.pow (g + h * x) q * ((g + h * x))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv0 x, hdf, hq0, hr0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H3, H4, H1v, H2v, H3v, H4v, H1n, H2n, H3n, H4n, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x) m = X0 at *
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (g + h * x) q = X3 at *
  generalize q0 x = Q0 at *
  generalize eT0 : a + b * x = Y0 at *
  generalize eT1 : c + d * x = Y1 at *
  generalize eT2 : e + f * x = Y2 at *
  generalize eT3 : g + h * x = Y3 at *
  field_simp
  subst eT0 eT1 eT2 eT3
  ring

theorem rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.conditions rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.body rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.result rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.integrals := by
  refine L.reduction_holds_const_mul_add_remainder (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q at *
  obtain ⟨s1, h1⟩ := hc
  obtain ⟨⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩, H4⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0 hdf
  refine ⟨r0, fun x hF => ?_⟩
  obtain ⟨⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩, H4⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have p1 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := e + f * x) (e := p + -1) (r := P.pow (e + f * x) p * ((e + f * x))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := g + h * x) (e := q + -1) (r := P.pow (g + h * x) q * ((g + h * x))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv0 x, hdf, hq0, hr0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H3, H4, H1v, H2v, H3v, H4v, H1n, H2n, H3n, H4n, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x) m = X0 at *
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (g + h * x) q = X3 at *
  generalize q0 x = Q0 at *
  generalize eT0 : a + b * x = Y0 at *
  generalize eT1 : c + d * x = Y1 at *
  generalize eT2 : e + f * x = Y2 at *
  generalize eT3 : g + h * x = Y3 at *
  field_simp
  subst eT0 eT1 eT2 eT3
  ring

theorem rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion.heads]) _ rfl)⟩

end OSR.Rubi
