module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Reverse the binomial without restrictions on the inner exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem reverse_binomial (L : InterpretationLaws I P) (a b : 𝕜) {x m n : 𝕜} (j : ℤ)
    (hm : P.powDefined x m) (hn : P.powDefined x n)
    (hp : P.powDefined (a + b * P.pow x n) (j : 𝕜)) :
    P.powDefined x (m + n * (j : 𝕜)) ∧ P.powDefined x (-n) ∧
    P.powDefined (b + a * P.pow x (-n)) (j : 𝕜) ∧
    P.pow x (m + n * (j : 𝕜)) * P.pow (b + a * P.pow x (-n)) (j : 𝕜) =
      P.pow x m * P.pow (a + b * P.pow x n) (j : 𝕜) := by
  have hn0 := L.pow_ne hn
  have h := L.alg.mul_int x n j hn
  have hadd := L.alg.add x m (n * (j : 𝕜)) hm h.1
  have hr : b + a * P.pow x (-n) = (a + b * P.pow x n) * (P.pow x n)⁻¹ := by
    rw [L.pow_neg hn]
    field_simp
    <;> ring
  have hR := mul_ne_zero (L.pow.ne_zero _ _ hp) (inv_ne_zero hn0)
  refine ⟨hadd.1, L.pow_neg_defined hn, (by rw [hr]; exact L.pow.int_defined _ j hR), ?_⟩
  rw [hadd.2, h.2, hr, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  have hh := zpow_ne_zero j hn0
  field_simp

/-- Reversing the binomial splits only the outer integer power. -/
def rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower : CalculusRule := { rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower"
  conditions := [.int (.var "p")] }

private theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower.conditions rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower.body
      rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower.result rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower, rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, L.fn.sinh_def, neg_one_mul] at hc hF ⊢
  obtain ⟨j, hj⟩ := hc
  rw [hj] at hF ⊢
  obtain ⟨hm, hn, hp⟩ := hF
  obtain ⟨hm', hn', hp', hv⟩ := reverse_binomial L _ _ j hm hn hp
  exact ⟨⟨hm', hn', hp'⟩, Or.inl hv⟩

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower_holds_real : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower.HoldsForAllExponents .real :=
  rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower_holds_of_laws .real

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower_holds_complex : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithIntegerOuterPower_holds_of_laws .complex

/-- Reversing the binomial splits only the outer integer power. -/
def rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower : CalculusRule := { rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower"
  conditions := [.int (.var "p")] }

private theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower.conditions rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower.body
      rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower.result rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower, rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, L.fn.cosh_def, neg_one_mul] at hc hF ⊢
  obtain ⟨j, hj⟩ := hc
  rw [hj] at hF ⊢
  obtain ⟨hm, hn, hp⟩ := hF
  obtain ⟨hm', hn', hp', hv⟩ := reverse_binomial L _ _ j hm hn hp
  exact ⟨⟨hm', hn', hp'⟩, Or.inl hv⟩

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower_holds_real : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower.HoldsForAllExponents .real :=
  rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower_holds_of_laws .real

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower_holds_complex : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithIntegerOuterPower_holds_of_laws .complex

end OSR.Rubi
