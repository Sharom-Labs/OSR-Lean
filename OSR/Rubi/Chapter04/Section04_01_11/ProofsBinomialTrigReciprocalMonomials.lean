module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Reciprocal binomial powers with no directional order tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder : CalculusRule := { rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting with
  id := "integration.rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:19"
  conditions := [.int (.var "p")] }

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder.conditions rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder.body rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder.result rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder, rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨hm, hn, hB⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnz := L.pow_ne hn
  obtain ⟨hk, ek⟩ := L.alg.mul_int x n k hn
  obtain ⟨hmk, emk⟩ := L.alg.add x m (n * k) hm hk
  have e : a + b * P.pow x n = P.pow x n * (b + a * P.pow x (-n)) := by
    rw [L.pow_neg hn]
    field_simp
    ring
  have hA : b + a * P.pow x (-n) ≠ 0 := by
    have h := L.pow.ne_zero _ _ hB
    rw [e] at h
    exact right_ne_zero_of_mul h
  refine ⟨⟨hmk, hneg, L.pow.int_defined _ k hA⟩, ?_⟩
  rw [emk, ek, L.pow.pow_int, L.pow.pow_int, e, mul_zpow]
  exact .inl (by ring)

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder_holds_real : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder.HoldsForAllExponents .real :=
  rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder_instance_real :
    let r := rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder, rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder_holds_complex : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder_instance_complex :
    let r := rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewritingAtArbitraryMonomialOrder, rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

def rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder : CalculusRule := { rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting with
  id := "integration.rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:20"
  conditions := [.int (.var "p")] }

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder.conditions rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder.body rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder.result rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder, rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨hm, hn, hB⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnz := L.pow_ne hn
  obtain ⟨hk, ek⟩ := L.alg.mul_int x n k hn
  obtain ⟨hmk, emk⟩ := L.alg.add x m (n * k) hm hk
  have e : a + b * P.pow x n = P.pow x n * (b + a * P.pow x (-n)) := by
    rw [L.pow_neg hn]
    field_simp
    ring
  have hA : b + a * P.pow x (-n) ≠ 0 := by
    have h := L.pow.ne_zero _ _ hB
    rw [e] at h
    exact right_ne_zero_of_mul h
  refine ⟨⟨hmk, hneg, L.pow.int_defined _ k hA⟩, ?_⟩
  rw [emk, ek, L.pow.pow_int, L.pow.pow_int, e, mul_zpow]
  exact .inl (by ring)

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder_holds_real : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder.HoldsForAllExponents .real :=
  rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder_instance_real :
    let r := rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder, rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder_holds_complex : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder_instance_complex :
    let r := rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewritingAtArbitraryMonomialOrder, rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
