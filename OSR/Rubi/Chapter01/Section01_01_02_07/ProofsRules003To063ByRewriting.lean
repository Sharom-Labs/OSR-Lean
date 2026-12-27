module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.7 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm` with a change: the conditions a ≠ 0 and b ≠ 0. Without it: the result divides by a b, so
it has no value where that is 0, although the integrand has one. -/
def rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate : CalculusRule := {rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm with
  id := rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.id ++ "Nondegenerate"
  conditions := rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]}

theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.conditions rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.body rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.result rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  replace H3 := H3.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H3 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (a + b * x ^ 2) 2 * (a + b * x ^ 2)) 1 H3
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H4 ⊢
  have hn1 : a * b * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show a * b * I.root (a + b * x ^ 2) 2 = a * b * I.root (a + b * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H3)))
  refine ⟨⟨⟨hr1, hn1⟩, fun _ => (L.pow.ne_zero _ _ H3)⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H3))
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_real : rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.HoldsForAllExponents .real := (rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_complex : rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion` with a change: the point x = c/d is left out (`excluded`: c - d x). Without it: the
integrand has a finite value at the zero of c - d x, but the result or a new integrand divides by 0
there. -/
def rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate : CalculusRule := {rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion with
  id := rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.id ++ "Nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]}

/-- The heads `rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.body)
      rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.result rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate, rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hn1 : -c + d * x ≠ 0 := fun h => H6 (by linear_combination -1 * h)
  have hn2 : c ^ 2 + -1 * d ^ 2 * x ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * x ^ 2 = (-1) * (-c + d * x) * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn2⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : c ^ 2 + -1 * d ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : c + -1 * d * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.conditions rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.body [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "d" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate, rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion])
  refine (eventually_ne_zero_linear (env "c") (b := -1 * env "d")
    (mul_ne_zero (by norm_num) h0) t).mono fun v hv => ?_
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue] using hv⟩

theorem rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.heads rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.heads], fun E _ => ⟨rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E),
    ((rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.heads rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate.heads], fun E _ => ⟨rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
    ((rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting` with a change: the point x = c/d is left out (`excluded`: c - d x). Without it: the
integrand has a finite value at the zero of c - d x, but the result or a new integrand divides by 0
there. -/
def rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.var "n"), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]}

/-- The heads `rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body)
      rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn2 : -c + d * x ≠ 0 := fun h => H6 (by linear_combination -1 * h)
  have hn3 : c ^ 2 + -1 * d ^ 2 * x ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * x ^ 2 = (-1) * (-c + d * x) * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H7))
  have hk : c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ = 1 / (c + d * x) := by
    rw [eq_div_iff hx1]
    linear_combination mul_inv_cancel₀ hn3
  have hn1 : c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ ≠ 0 := by
    rw [hk]
    exact div_ne_zero (one_ne_zero) ((L.pow.ne_zero _ _ H7))
  have hp2 := L.pow_eq_of_zpow_eq (v := c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (c + d * x) ^ k1) (-k1) (hn1)
      (by push_cast; ring) (by
      rw [hk, one_div, ← zpow_neg_one, ← zpow_mul (c + d * x), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H8, ⟨hn3, hn3⟩, hp2.1⟩, ?_⟩
  ring

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "d" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting])
  refine (eventually_ne_zero_linear (env "c") (b := -1 * env "d")
    (mul_ne_zero (by norm_num) h0) t).mono fun v hv => ?_
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue] using hv⟩

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.heads rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.heads], fun E _ => ⟨rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E),
    ((rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.heads rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.heads], fun E _ => ⟨rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
    ((rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting` with a change: the absolute value |1 + b x²/a| under the root, in the coefficient and
in the integral that remains. The variant holds for every a ≠ 0. Without it: over ℝ the printed
result contains √(1 + b x²/a), which has no value for a < 0 where the integrand has one. The printed
form is right over ℝ exactly for a > 0, and RUBI uses the rule when a is not known to be positive.
-/
def rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingCorrected : CalculusRule := {rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting with
  id := rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting.id ++ "Corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0)]}

theorem rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingCorrected_holds_real : rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < a + b * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact hF.2.2)
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < a + b * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact hF.2.2)
    have hy : 0 < a + b * y ^ 2 := pos_of_real_sqrt_ne_zero (by exact hG.2.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting` with a change: the absolute value |1 + b x²/a| under the root, in the coefficient and
in the integral that remains. The variant holds for every a ≠ 0. Without it: over ℝ the printed
result contains √(1 + b x²/a), which has no value for a < 0 where the integrand has one. The printed
form is right over ℝ exactly for a > 0, and RUBI uses the rule when a is not known to be positive.
-/
def rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingCorrected : CalculusRule := {rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting with
  id := rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting.id ++ "Corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0)]}

theorem rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingCorrected_holds_real : rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < a + b * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact right_ne_zero_of_mul hF.2)
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < a + b * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact right_ne_zero_of_mul hF.2)
    have hy : 0 < a + b * y ^ 2 := pos_of_real_sqrt_ne_zero (by exact right_ne_zero_of_mul hG.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

end OSR.Rubi
