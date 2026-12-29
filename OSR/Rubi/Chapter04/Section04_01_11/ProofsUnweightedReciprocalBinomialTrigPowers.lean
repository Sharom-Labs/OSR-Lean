module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Reciprocal binomial powers of unweighted sine and cosine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder : CalculusRule := { rubi04_01_11Rule007BinomialPowerTimesSinRewriting with
  id := "integration.rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:7"
  conditions := [.int (.var "p")] }

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder.conditions rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder.body rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder.result rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder, rubi04_01_11Rule007BinomialPowerTimesSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨hn, hB⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnz := L.pow_ne hn
  obtain ⟨hk, ek⟩ := L.alg.mul_int x n k hn
  have e : a + b * P.pow x n = P.pow x n * (b + a * P.pow x (-n)) := by
    rw [L.pow_neg hn]
    field_simp
    ring
  have hA : b + a * P.pow x (-n) ≠ 0 := by
    have h := L.pow.ne_zero _ _ hB
    rw [e] at h
    exact right_ne_zero_of_mul h
  refine ⟨⟨hk, hneg, L.pow.int_defined _ k hA⟩, ?_⟩
  rw [ek, L.pow.pow_int, L.pow.pow_int, e, mul_zpow]
  exact .inl (by ring)

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder_holds_real : rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder.HoldsForAllExponents .real :=
  rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder_instance_real :
    let r := rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder, rubi04_01_11Rule007BinomialPowerTimesSinRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder_holds_complex : rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder_instance_complex :
    let r := rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule007BinomialPowerTimesSinRewritingAtIntegerOuterOrder, rubi04_01_11Rule007BinomialPowerTimesSinRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

def rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder : CalculusRule := { rubi04_01_11Rule008BinomialPowerTimesCosRewriting with
  id := "integration.rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:8"
  conditions := [.int (.var "p")] }

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder.conditions rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder.body rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder.result rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder, rubi04_01_11Rule008BinomialPowerTimesCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨hn, hB⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnz := L.pow_ne hn
  obtain ⟨hk, ek⟩ := L.alg.mul_int x n k hn
  have e : a + b * P.pow x n = P.pow x n * (b + a * P.pow x (-n)) := by
    rw [L.pow_neg hn]
    field_simp
    ring
  have hA : b + a * P.pow x (-n) ≠ 0 := by
    have h := L.pow.ne_zero _ _ hB
    rw [e] at h
    exact right_ne_zero_of_mul h
  refine ⟨⟨hk, hneg, L.pow.int_defined _ k hA⟩, ?_⟩
  rw [ek, L.pow.pow_int, L.pow.pow_int, e, mul_zpow]
  exact .inl (by ring)

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder_holds_real : rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder.HoldsForAllExponents .real :=
  rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder_instance_real :
    let r := rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder, rubi04_01_11Rule008BinomialPowerTimesCosRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder_holds_complex : rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder_instance_complex :
    let r := rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule008BinomialPowerTimesCosRewritingAtIntegerOuterOrder, rubi04_01_11Rule008BinomialPowerTimesCosRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
