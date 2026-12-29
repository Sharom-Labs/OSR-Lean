module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # The cosine chart for the tangent rewrite -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The cosine whose zeros are the tangent poles. -/
def Section04_01_05.cosineChart : Expr :=
  .app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))

open Section04_01_05

/-- The written tangent is defined precisely away from zeros of cosine. -/
def rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart : CalculusRule :=
  { rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:16"
    excluded := [cosineChart]
    conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0), .int (.var "n"),
      .or (.ne (.var "d") (.int 0)) (.ne (.app1 .cos (.var "c")) (.int 0))] }

def rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.heads : List HeadSemantics := []

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

set_option linter.unusedSimpArgs false in
private theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.conditions (undefinedAtZerosOf rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.body rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.excluded) rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.result
      rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.integrals := by
  refine L.linear_combination_holds_away_from_excluded _ (by decide) fun env hc x hN => ?_
  obtain ⟨hF, hC, _⟩ := hN.self_of_nhds
  have hc0 := hC.2
  clear hN hC
  simp only [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart, rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting, cosineChart, linearInXWithCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF hc0 ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hm, ⟨k, rfl⟩, -⟩ := hc
  obtain rfl : m = -(k : 𝕜) := by linear_combination hm
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int] at *
  have hu := hF.2
  have h1 : a + b * I.tan (c + d * x) = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (I.cos (c + d * x))⁻¹ := by
    rw [L.fn.tan_eq]
    field_simp
  rw [h1, mul_zpow, inv_zpow]
  exact ⟨⟨L.fn.tan_of _ hc0, mul_ne_zero hu (inv_ne_zero hc0)⟩, mul_comm _ _⟩

private theorem cosine_chart_zeros_are_isolated [CharZero 𝕜] (T : TrigAndExpLaws I) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.conditions rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.body [cosineChart] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  have h := hc _ (List.mem_of_getElem? (i := 2) rfl)
  have h' : env "d" ≠ 0 ∨ I.cos (env "c") ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
  have hv : ∀ᶠ v in 𝓝[≠] t, I.cos (env "c" + env "d" * v) ≠ 0 := by
    by_cases hd : env "d" = 0
    · exact Eventually.of_forall fun _ => by simpa [hd] using (h'.resolve_left (fun h => h hd) : I.cos (env "c") ≠ 0)
    · exact T.eventually_cos_linear_ne_zero (env "c") hd t
  exact hv.mono fun v hv => ⟨by trivial, by simpa [cosineChart, linearInXWithCoefficients, evalWithPowers] using hv⟩

/-- The real rewrite applies on every chart of the written tangent. -/
theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart_holds_real :
    rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.HoldsForAllExponentsWithHeads rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.heads .real := by
  exact ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.heads],
    fun E _ => ⟨
      cosine_chart_zeros_are_isolated (TrigAndExpLaws.realWithHeads E),
      rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

/-- The complex rewrite has the same tangent restriction; the orders are integral. -/
theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart_holds_complex :
    rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.HoldsForAllExponentsWithHeads rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.heads .complex := .of_off_all_cuts (by decide) <| by
  exact ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart.heads],
    fun E _ => ⟨
      cosine_chart_zeros_are_isolated (TrigAndExpLaws.complexWithHeads E),
      rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

/-- At order −1, a moving phase with nonzero sine coefficient is admitted. -/
theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart_instance_real :
    let env : String → ℝ := fun s => if s = "c" ∨ s = "x" then 0 else if s = "n" then -1 else 1
    let r := rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env (undefinedAtZerosOf r.body r.excluded) := by
  norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart, rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting, cosineChart, undefinedAtZerosOf, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At order −1, a moving phase with nonzero sine coefficient is admitted. -/
theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart_instance_complex :
    let env : String → ℂ := fun s => if s = "c" ∨ s = "x" then 0 else if s = "n" then -1 else 1
    let r := rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env (undefinedAtZerosOf r.body r.excluded) := by
  norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingOnCosineChart, rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting, cosineChart, undefinedAtZerosOf, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
