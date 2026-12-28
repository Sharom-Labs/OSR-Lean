module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.RealPowers
import OSR.Toolkit.TrigReduction

@[expose] public noncomputable section

/-! # Factoring and rationalizing a linear–quadratic integrand

Factoring a shared-root quadratic uses the conjugate-product law. The
reciprocal rewrite needs no exponent test: its new denominator can only
introduce an isolated zero, unless the original integrand has no domain.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed expression with the domain checks used by its proof. -/
def rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions : CalculusRule := { rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "WithProductBranchConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:6"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)] }

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.conditions rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.body rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.result rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions, rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(b * c) / d ^ 2) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ hHo1 (L.lt_inv _ hHo2))
    · exact hHo2
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H8)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H8, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H8)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := n + p) (r := P.pow (c + d * x) n * P.pow (c + d
      * x) p) 1 1 0 H7 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, ⟨H1, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions_holds_real : rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.HoldsForAllExponents .real := rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions_holds_complex : rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions_instance_real :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.body := by
  norm_num [rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions, rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  exact ⟨1, by simp⟩

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions.body := by
  norm_num [rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewritingWithProductBranchConditions, rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]
  exact ⟨1, by simp⟩

/-- The printed expression with the domain checks used by its proof. -/
def rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros : CalculusRule := { rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "AtIsolatedZeros"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:64"
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]
  conditions := [] }

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (reciprocal : ∀ v n, P.powDefined v n → P.powDefined v⁻¹ (-n) ∧ P.pow v⁻¹ (-n) = P.pow v n) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.body)
      rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.result rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H6, H7, H8⟩ := hF
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn2 : -c + d * x ≠ 0 := fun h => H6 (by linear_combination -1 * h)
  have hn3 : c ^ 2 + -1 * d ^ 2 * x ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * x ^ 2 = (-1) * (-c + d * x) * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H7))
  have hk : c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ = 1 / (c + d * x) := by
    rw [eq_div_iff hx1]
    linear_combination mul_inv_cancel₀ hn3
  obtain ⟨hr, heq⟩ := reciprocal _ _ H7
  simp only [neg_one_mul, one_div] at hk hn3
  simp only [neg_one_mul, hk, heq]
  exact ⟨⟨H8, ⟨hn3, hn3⟩, hr⟩, by simp [mul_comm]⟩

/-- A constant excluded expression is nonzero wherever the source has a value. -/
private theorem isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.conditions rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.body rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.excluded := by
  intro env _ t hF e he
  have hm : e = (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) := by
    simpa [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting] using he
  subst e
  have hF' : P.powDefined (env "c" + env "d" * t) (env "n") := by
    have ht := hF.self_of_nhds
    simp [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, Function.update] at ht
    exact ht.1
  by_cases hd : env "d" = 0
  · have hc : env "c" ≠ 0 := by simpa [hd] using L.pow.ne_zero _ _ hF'
    exact .of_forall fun v => by
      simp [DefinedWithPowers, evalWithPowers, Function.update, hd, hc]
  · refine (eventually_ne_zero_linear (env "c") (b := -1 * env "d") (mul_ne_zero (by norm_num) hd) t).mono fun v hv => ?_
    simpa [DefinedWithPowers, evalWithPowers, Function.update] using hv

/-- No extra head meanings are needed. -/
def rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.heads : List HeadSemantics := []

private theorem real_reciprocal_power (E : HeadInterpretation ℝ) (u q : ℝ)
    (h : (PowerExtension.realWithHeads E).powDefined u q) :
    (PowerExtension.realWithHeads E).powDefined u⁻¹ (-q) ∧
      (PowerExtension.realWithHeads E).pow u⁻¹ (-q) = (PowerExtension.realWithHeads E).pow u q := by
  change RealPowerIsDefined u q at h
  change RealPowerIsDefined u⁻¹ (-q) ∧ u⁻¹ ^ (-q) = u ^ q
  rcases h with hp | ⟨hu, k, rfl⟩
  · exact ⟨.inl (inv_pos.mpr hp), by rw [Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv]⟩
  · have hk : - (k : ℝ) = ((-k : ℤ) : ℝ) := by push_cast; rfl
    rw [hk, Real.rpow_intCast, Real.rpow_intCast, inv_zpow, zpow_neg, inv_inv]
    exact ⟨.inr ⟨inv_ne_zero hu, -k, rfl⟩, rfl⟩

private theorem complex_reciprocal_power (E : HeadInterpretation ℂ) (u q : ℂ)
    (h : (PowerExtension.complexWithHeads E).powDefined u q) :
    (PowerExtension.complexWithHeads E).powDefined u⁻¹ (-q) ∧
      (PowerExtension.complexWithHeads E).pow u⁻¹ (-q) = (PowerExtension.complexWithHeads E).pow u q := by
  change (u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ k : ℤ, q = k) at h
  change (u⁻¹ ∈ Complex.slitPlane ∨ u⁻¹ ≠ 0 ∧ ∃ k : ℤ, -q = k) ∧ u⁻¹ ^ (-q) = u ^ q
  rcases h with hu | ⟨hu, k, rfl⟩
  · have hu0 := Complex.slitPlane_ne_zero hu
    refine ⟨.inl (Section01_01_02_01.inv_mem_slitPlane_of_mem hu), ?_⟩
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hu0), Complex.cpow_def_of_ne_zero hu0,
      Complex.log_inv _ (Complex.mem_slitPlane_iff_arg.1 hu).1, neg_mul_neg]
  · have hk : - (k : ℂ) = ((-k : ℤ) : ℂ) := by push_cast; rfl
    rw [hk, Complex.cpow_intCast, Complex.cpow_intCast, inv_zpow, zpow_neg, inv_inv]
    exact ⟨.inr ⟨inv_ne_zero hu, -k, rfl⟩, rfl⟩

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros_holds_real :
    rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.heads .real := 
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.heads], fun E _ =>
    let L := InterpretationLaws.realWithHeads E
    ⟨isolated L, (rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros_holds_of_laws L (real_reciprocal_power E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros_holds_complex :
    rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.heads], fun E _ =>
    let L := InterpretationLaws.complexWithHeads E
    ⟨isolated L, (rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros_holds_of_laws L (complex_reciprocal_power E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros_instance_real :
    let env : String → ℝ := fun k => if k = "d" ∨ k = "x" ∨ k = "p" then 0 else if k = "n" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.body := by
  norm_num [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros_instance_complex :
    let env : String → ℂ := fun k => if k = "d" ∨ k = "x" ∨ k = "p" then 0 else if k = "n" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros.body := by
  norm_num [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewritingAtIsolatedZeros, rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi
