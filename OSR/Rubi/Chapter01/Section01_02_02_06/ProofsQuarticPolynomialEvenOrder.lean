module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRules001To007AndUnreleasedRules007To009AndVersion4_16Rule003
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.6: quartic reduction at every nonnegative even order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The polynomial quotient and remainder also apply at order zero. -/
def rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder : CalculusRule := { rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p.m:5"
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)] }

def rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads : List HeadSemantics := rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.conditions rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.body rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.result rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, c4, c5, c6⟩ := hc
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 * (k : 𝕜) := by
    rcases c2 with h | h
    · exact even_natural LP c1 h
    · refine ⟨0, ?_⟩
      have hm : m = 0 := (mul_eq_zero.mp h).resolve_right (inv_ne_zero (by norm_num))
      simpa using hm
  have hnn : ¬ 2 * (k : ℤ) < 0 := by omega
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_two_mul, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r2, hq, hr, hv⟩ := division_even hQ hR
      (f := ⟨fun v => v ^ (2 * (k : ℤ)) * I.ext.fn "Pq" [v ^ 2], fun _ => True⟩) (p := Polynomial.X ^ k * hf.choose)
      (fun v => ⟨trivial, by
        rw [Polynomial.eval_mul, ← (hf.choose_spec _).2, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
        norm_cast⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r + r2 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have hz : x ^ (2 * (k : ℤ)) = (x ^ (k : ℤ)) ^ 2 := by rw [zpow_mul', zpow_ofNat]
  have hvx : I.ext.fn "Pq" [x ^ 2] =
      (q x * (a + b * x ^ 2 + c * x ^ 4) + (r + r2 * x ^ 2)) * ((x ^ (k : ℤ)) ^ 2)⁻¹ := by
    rw [← hv x, hz]
    field_simp
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k : 𝕜)) (r := ((x) ^ ((k : ℤ))) ^ 2) ((2) * ((k : ℤ))) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k : 𝕜) + -1) (r := (((x) ^ ((k : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((k : ℤ)) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((k : ℤ)) H1n
  simp only [hvx, hdf, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H2v, H1n, H2n, c1, c2, c4, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (x) ^ ((k : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder .complex := .of_off_all_cuts (by decide) rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_off_all_cuts

def quarticEvenOrderSample : String → ℝ
  | "m" | "b" => 0
  | _ => 1

/-- A quartic with nonzero discriminant and the constant polynomial factor 1. -/
theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_instance :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads ∧
      (∀ c ∈ rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) quarticEvenOrderSample c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update quarticEvenOrderSample "x" 1) rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.body ∧
      ¬ (∀ c ∈ rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) quarticEvenOrderSample c) := by
  obtain ⟨E₀, h₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_real.1
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads := by
    intro h hh m hm
    have h0 := h₀ h hh m hm
    cases m <;> exact h0
  have hP := hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl
  have hzero : (FieldInterpretation.real.withHeadInterpretation E).toInt? 0 = some 0 :=
    ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by norm_num)
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · norm_num [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      quarticEvenOrderSample, Expr.closed, hzero, PowerExtension.realWithHeads, Real.rpow_neg_one]
    refine ⟨trivial, ?_, (hP _ _).2 ?_⟩
    · exact ⟨⟨1, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩
    · simp only [evalBodiesAsFunctionsWithPowers, evalWithPowers, DefinedWithPowers,
        evalArgumentsWithPowers, DefinedArgumentsWithPowers, Function.update_self]
      exact ⟨1, fun v => ⟨⟨⟨trivial, trivial⟩, trivial⟩, by simp [FieldInterpretation.withHeadInterpretation, E]⟩⟩
  · norm_num [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, quarticEvenOrderSample, Function.update,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, E, PowerExtension.realWithHeads, Expr.closed]
  · intro h
    have h₁ := h (.gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, quarticEvenOrderSample,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h₁

/-- The older Rubi listing has the same reduction and differs only in metadata. -/
def rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder : CalculusRule := { rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:7"
  conditions := rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.conditions }

def rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads : List HeadSemantics := rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads

theorem rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder .real :=
  rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_real

theorem rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_holds_off_all_cuts

theorem rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_instance :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.heads ∧
      (∀ c ∈ rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) quarticEvenOrderSample c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update quarticEvenOrderSample "x" 1) rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder.body ∧
      ¬ (∀ c ∈ rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) quarticEvenOrderSample c) :=
  rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionNonnegativeEvenOrder_instance

end OSR.Rubi
