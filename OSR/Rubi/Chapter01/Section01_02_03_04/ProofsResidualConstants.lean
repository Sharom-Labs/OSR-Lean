module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules015To099
import Mathlib.Data.String.Basic
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.4: reductions with constants from a remainder -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.body rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.result rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ e, ConditionHoldsWithPowers I P env (.defined e) ↔ TermIsDefined I P env e := fun e => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2
  simp only [rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, rfl, c6, c7, c8, c9, c10, c11⟩ := hc
  obtain ⟨hrd, r', hr⟩ := c1
  simp only [hr, hrd, c6, not_false_eq_true, true_and, and_self] at c9 c10 c11 ⊢
  obtain ⟨⟨H1, ⟨H2, H3⟩⟩, ⟨⟨H4, H5⟩, H6⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H6n := L.pow.ne_zero _ _ H6
  have H6v := L.pow_ne H6
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have c9n := L.pow.ne_zero _ _ c9
  have c9v := L.pow_ne c9
  have c9l := left_ne_zero_of_mul c9n
  have c9r := right_ne_zero_of_mul c9n
  have c10n := L.pow.ne_zero _ _ c10
  have c10v := L.pow_ne c10
  have c11n := L.pow.ne_zero _ _ c11
  have c11v := L.pow_ne c11
  have p1 := L.shift (v := x) (e := 2 * n) (r := (P.pow (x) n) ^ 2) (2) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H6 H6n H6v c9 c9n c9v c10 c10n c10v c11 c11n c11v
  have p2 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * P.pow x n) (e := q + -1) (r := P.pow (d + e * P.pow x n) q * ((d + e * P.pow x n))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + -1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p * ((a + b * P.pow x n + c * (P.pow (x) n) ^ 2))⁻¹) (1) ((-1)) H6 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H6n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := 2 * n + -1) (r := (P.pow (x) n) ^ 2 * ((x))⁻¹) (2) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1) (r := ((x) ^ (r') * (x))) (r' + (1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1 + -1) (r := (x) ^ (r')) (r') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q * (d + e * P.pow x n)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := d + e * P.pow x n) (e := q + 1 + -1) (r := P.pow (d + e * P.pow x n) q) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜)) (r := (x) ^ (r')) (r') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + -1) (r := ((x) ^ (r') * ((x))⁻¹)) (r' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.shift (v := x) (e := m + -1 * (r' : 𝕜)) (r := P.pow (x) m * ((x) ^ (r'))⁻¹) (1) (-(r')) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.shift (v := x) (e := m + -1 * (r' : 𝕜) + -1) (r := P.pow (x) m * (((x) ^ (r'))⁻¹ * ((x))⁻¹)) (1) (-(r') + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have z0 := zpow_ne_zero (r') H1n
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, z0, H1, H3, H2, H6, H5, c9, c10, c11, H1v, H2v, c10v, c9v, c11v, H3v, H6v, H1n, H3n, H2n, H6n, H5n, c9n, c10n, c11n, hrd, c2, c3, c6, c7, c9, c10, c11, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p = X0 at *
  generalize P.pow (d + e * P.pow x n) q = X1 at *
  generalize P.pow (x) m = X2 at *
  generalize P.pow (x) n = X3 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) p = X4 at *
  generalize P.pow (-1 * d) ((m + -1 * (r' : 𝕜)) * n⁻¹ + -1 * 1) = X5 at *
  generalize P.pow (e) (2 * p + (m + -1 * (r' : 𝕜)) * n⁻¹) = X6 at *
  generalize (x) ^ (r') = Z0 at *
  generalize eT0 : a + b * P.pow x n + c * (P.pow (x) n) ^ 2 = Y0 at *
  generalize eT1 : d + e * P.pow x n = Y1 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eT1 eD0
  ring

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.withConstantsOffCut with id := "integration.rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads]) rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_off_all_cuts

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.conditions rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.body rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.result rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ e, ConditionHoldsWithPowers I P env (.defined e) ↔ TermIsDefined I P env e := fun e => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2
  simp only [rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, rfl, c6, c7, c8, c9, c10, c11⟩ := hc
  obtain ⟨hrd, r', hr⟩ := c1
  simp only [hr, hrd, c6, not_false_eq_true, true_and, and_self] at c9 c10 c11 ⊢
  obtain ⟨⟨H1, ⟨H2, H3⟩⟩, ⟨H4, H5⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have c9n := L.pow.ne_zero _ _ c9
  have c9v := L.pow_ne c9
  have c9l := left_ne_zero_of_mul c9n
  have c9r := right_ne_zero_of_mul c9n
  have c10n := L.pow.ne_zero _ _ c10
  have c10v := L.pow_ne c10
  have c11n := L.pow.ne_zero _ _ c11
  have c11v := L.pow_ne c11
  have p1 := L.shift (v := x) (e := 2 * n) (r := (P.pow (x) n) ^ 2) (2) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H5 H5n H5v c9 c9n c9v c10 c10n c10v c11 c11n c11v
  have p2 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * P.pow x n) (e := q + -1) (r := P.pow (d + e * P.pow x n) q * ((d + e * P.pow x n))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + c * (P.pow (x) n) ^ 2) (e := p + -1) (r := P.pow (a + c * (P.pow (x) n) ^ 2) p * ((a + c * (P.pow (x) n) ^ 2))⁻¹) (1) ((-1)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := 2 * n + -1) (r := (P.pow (x) n) ^ 2 * ((x))⁻¹) (2) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1) (r := ((x) ^ (r') * (x))) (r' + (1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1 + -1) (r := (x) ^ (r')) (r') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q * (d + e * P.pow x n)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := d + e * P.pow x n) (e := q + 1 + -1) (r := P.pow (d + e * P.pow x n) q) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜)) (r := (x) ^ (r')) (r') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + -1) (r := ((x) ^ (r') * ((x))⁻¹)) (r' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.shift (v := x) (e := m + -1 * (r' : 𝕜)) (r := P.pow (x) m * ((x) ^ (r'))⁻¹) (1) (-(r')) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.shift (v := x) (e := m + -1 * (r' : 𝕜) + -1) (r := P.pow (x) m * (((x) ^ (r'))⁻¹ * ((x))⁻¹)) (1) (-(r') + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have z0 := zpow_ne_zero (r') H1n
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, z0, H1, H3, H2, H5, H4, c9, c10, c11, H1v, H2v, c10v, c9v, c11v, H3v, H5v, H1n, H3n, H2n, H5n, H4n, c9n, c10n, c11n, hrd, c2, c3, c6, c7, c9, c10, c11, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * P.pow x n) q = X0 at *
  generalize P.pow (a + c * (P.pow (x) n) ^ 2) p = X1 at *
  generalize P.pow (x) m = X2 at *
  generalize P.pow (x) n = X3 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) p = X4 at *
  generalize P.pow (-1 * d) ((m + -1 * (r' : 𝕜)) * n⁻¹ + -1 * 1) = X5 at *
  generalize P.pow (e) (2 * p + (m + -1 * (r' : 𝕜)) * n⁻¹) = X6 at *
  generalize (x) ^ (r') = Z0 at *
  generalize eT0 : d + e * P.pow x n = Y0 at *
  generalize eT1 : a + c * (P.pow (x) n) ^ 2 = Y1 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eT1 eD0
  ring

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.withConstantsOffCut with id := "integration.rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads]) rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_off_all_cuts

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.body rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.result rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ e, ConditionHoldsWithPowers I P env (.defined e) ↔ TermIsDefined I P env e := fun e => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2
  simp only [rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, rfl, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hc
  obtain ⟨hrd, r', hr⟩ := c1
  obtain ⟨_, k', hk⟩ := c4
  rw [hr] at hk
  have hk2 : -1 * (m + -1 * (r' : 𝕜)) * n⁻¹ = -1 * (k' : 𝕜) := by rw [← hk]; ring
  simp only [hr, hk, hk2, hrd, c6, not_false_eq_true, true_and, and_self] at c10 c12 ⊢
  obtain ⟨⟨H1, ⟨H2, H3⟩⟩, ⟨⟨H4, H5⟩, H6⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H6n := L.pow.ne_zero _ _ H6
  have H6v := L.pow_ne H6
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have c10n := L.pow.ne_zero _ _ c10
  have c10v := L.pow_ne c10
  have c12n := L.pow.ne_zero _ _ c12
  have c12v := L.pow_ne c12
  have hd1l : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hd1r : d ≠ 0 := by assumption
  have hd1n : -1 * d ≠ 0 := mul_ne_zero hd1l hd1r
  have p1 := L.shift (v := x) (e := 2 * n) (r := (P.pow (x) n) ^ 2) (2) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H6 H6n H6v c10 c10n c10v c12 c12n c12v
  have p2 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * P.pow x n) (e := q + -1) (r := P.pow (d + e * P.pow x n) q * ((d + e * P.pow x n))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + -1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p * ((a + b * P.pow x n + c * (P.pow (x) n) ^ 2))⁻¹) (1) ((-1)) H6 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H6n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := 2 * n + -1) (r := (P.pow (x) n) ^ 2 * ((x))⁻¹) (2) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := (k' : 𝕜) + -1 * 1) (r := ((-1 * d) ^ (k') * ((-1 * d))⁻¹)) (k' + (-1)) hd1n
      (by push_cast; ring) (by simp only [zpow_add₀ hd1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1) (r := ((x) ^ (r') * (x))) (r' + (1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1 + -1) (r := (x) ^ (r')) (r') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q * (d + e * P.pow x n)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.shift (v := d + e * P.pow x n) (e := q + 1 + -1) (r := P.pow (d + e * P.pow x n) q) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := e) (e := 2 * p + (k' : 𝕜)) (r := P.pow (e) (2 * p) * (e) ^ (k')) (1) (k') c12 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ c12n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := -1 * (k' : 𝕜) + 1) (r := (((-1 * d) ^ (k'))⁻¹ * (-1 * d))) (-(k') + (1)) hd1n
      (by push_cast; ring) (by simp only [zpow_add₀ hd1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.pow_eq_of_zpow_eq (v := e) (e := -1 * (k' : 𝕜)) (r := ((e) ^ (k'))⁻¹) (-(k')) c12n
      (by push_cast; ring) (by simp only [zpow_add₀ c12n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.shift (v := x) (e := -1 * (m + -1 * (r' : 𝕜))) (r := (P.pow (x) m)⁻¹ * (x) ^ (r')) (-1) (r') H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.shift (v := x) (e := -1 * (m + -1 * (r' : 𝕜)) + -1) (r := (P.pow (x) m)⁻¹ * ((x) ^ (r') * ((x))⁻¹)) (-1) (r' + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have m0 := mul_zpow (-1) d (k')
  have z0 := zpow_ne_zero (k') hd1l
  have z1 := zpow_ne_zero (k') hd1r
  have z2 := zpow_ne_zero (r') H1n
  have z3 := zpow_ne_zero (k') c12n
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, m0, z0, z1, z2, z3, H1, H3, H2, H6, H5, c10, c12, H1v, H2v, c10v, c12v, H3v, H6v, H1n, H3n, H2n, H6n, H5n, c10n, c12n, hrd, c2, c3, c6, c7, c9, c10, c11, c12, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p = X0 at *
  generalize P.pow (d + e * P.pow x n) q = X1 at *
  generalize P.pow (x) m = X2 at *
  generalize P.pow (x) n = X3 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) p = X4 at *
  generalize P.pow (e) (2 * p) = X5 at *
  generalize (-1 : 𝕜) ^ (k') = Z0 at *
  generalize (d) ^ (k') = Z1 at *
  generalize (x) ^ (r') = Z2 at *
  generalize (e) ^ (k') = Z3 at *
  generalize eT0 : a + b * P.pow x n + c * (P.pow (x) n) ^ 2 = Y0 at *
  generalize eT1 : d + e * P.pow x n = Y1 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eT1 eD0
  ring

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.withConstantsOffCut with id := "integration.rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads]) rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_off_all_cuts

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.conditions rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.body rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.result rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ e, ConditionHoldsWithPowers I P env (.defined e) ↔ TermIsDefined I P env e := fun e => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2
  simp only [rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, rfl, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hc
  obtain ⟨hrd, r', hr⟩ := c1
  obtain ⟨_, k', hk⟩ := c4
  rw [hr] at hk
  have hk2 : -1 * (m + -1 * (r' : 𝕜)) * n⁻¹ = -1 * (k' : 𝕜) := by rw [← hk]; ring
  simp only [hr, hk, hk2, hrd, c6, not_false_eq_true, true_and, and_self] at c10 c12 ⊢
  obtain ⟨⟨H1, ⟨H2, H3⟩⟩, ⟨H4, H5⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have c10n := L.pow.ne_zero _ _ c10
  have c10v := L.pow_ne c10
  have c12n := L.pow.ne_zero _ _ c12
  have c12v := L.pow_ne c12
  have hd1l : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hd1r : d ≠ 0 := by assumption
  have hd1n : -1 * d ≠ 0 := mul_ne_zero hd1l hd1r
  have p1 := L.shift (v := x) (e := 2 * n) (r := (P.pow (x) n) ^ 2) (2) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H5 H5n H5v c10 c10n c10v c12 c12n c12v
  have p2 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * P.pow x n) (e := q + -1) (r := P.pow (d + e * P.pow x n) q * ((d + e * P.pow x n))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + c * (P.pow (x) n) ^ 2) (e := p + -1) (r := P.pow (a + c * (P.pow (x) n) ^ 2) p * ((a + c * (P.pow (x) n) ^ 2))⁻¹) (1) ((-1)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := 2 * n + -1) (r := (P.pow (x) n) ^ 2 * ((x))⁻¹) (2) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := (k' : 𝕜) + -1 * 1) (r := ((-1 * d) ^ (k') * ((-1 * d))⁻¹)) (k' + (-1)) hd1n
      (by push_cast; ring) (by simp only [zpow_add₀ hd1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1) (r := ((x) ^ (r') * (x))) (r' + (1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := (r' : 𝕜) + 1 + -1) (r := (x) ^ (r')) (r') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q * (d + e * P.pow x n)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.shift (v := d + e * P.pow x n) (e := q + 1 + -1) (r := P.pow (d + e * P.pow x n) q) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := e) (e := 2 * p + (k' : 𝕜)) (r := P.pow (e) (2 * p) * (e) ^ (k')) (1) (k') c12 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ c12n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := -1 * (k' : 𝕜) + 1) (r := (((-1 * d) ^ (k'))⁻¹ * (-1 * d))) (-(k') + (1)) hd1n
      (by push_cast; ring) (by simp only [zpow_add₀ hd1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.pow_eq_of_zpow_eq (v := e) (e := -1 * (k' : 𝕜)) (r := ((e) ^ (k'))⁻¹) (-(k')) c12n
      (by push_cast; ring) (by simp only [zpow_add₀ c12n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.shift (v := x) (e := -1 * (m + -1 * (r' : 𝕜))) (r := (P.pow (x) m)⁻¹ * (x) ^ (r')) (-1) (r') H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.shift (v := x) (e := -1 * (m + -1 * (r' : 𝕜)) + -1) (r := (P.pow (x) m)⁻¹ * ((x) ^ (r') * ((x))⁻¹)) (-1) (r' + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have m0 := mul_zpow (-1) d (k')
  have z0 := zpow_ne_zero (k') hd1l
  have z1 := zpow_ne_zero (k') hd1r
  have z2 := zpow_ne_zero (r') H1n
  have z3 := zpow_ne_zero (k') c12n
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, m0, z0, z1, z2, z3, H1, H3, H2, H5, H4, c10, c12, H1v, H2v, c10v, c12v, H3v, H5v, H1n, H3n, H2n, H5n, H4n, c10n, c12n, hrd, c2, c3, c6, c7, c9, c10, c11, c12, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * P.pow x n) q = X0 at *
  generalize P.pow (a + c * (P.pow (x) n) ^ 2) p = X1 at *
  generalize P.pow (x) m = X2 at *
  generalize P.pow (x) n = X3 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) p = X4 at *
  generalize P.pow (e) (2 * p) = X5 at *
  generalize (-1 : 𝕜) ^ (k') = Z0 at *
  generalize (d) ^ (k') = Z1 at *
  generalize (x) ^ (r') = Z2 at *
  generalize (e) ^ (k') = Z3 at *
  generalize eT0 : d + e * P.pow x n = Y0 at *
  generalize eT1 : a + c * (P.pow (x) n) ^ 2 = Y1 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eT1 eD0
  ring

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.withConstantsOffCut with id := "integration.rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads]) rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_off_all_cuts

end OSR.Rubi
