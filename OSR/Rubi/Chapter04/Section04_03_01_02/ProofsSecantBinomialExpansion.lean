module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules011To027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LinearCombinationSums

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning)
    (hB : I.ext.GivesMeaning Heads.binomial.sym Heads.binomialMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.conditions rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.body rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.result rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, -, ⟨k, hk⟩, hk0, -, -, ha, hb⟩ := hc
  obtain ⟨⟨hSec, hm⟩, hTan, hn⟩ := hF
  have h4 := L.pow.ne_zero _ _ hn
  have hN : ∃ N : ℕ, n = N := by
    have h := L.lt_intCast 0 k (by rwa [Int.cast_zero, ← hk])
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
    exact ⟨N, by rw [hk, Int.cast_natCast]⟩
  obtain ⟨N, rfl⟩ := hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  have h0 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  generalize I.tan (e + f * x) = T at *
  let term (i : 𝕜 → 𝕜) : PartialFunction 𝕜 :=
    ⟨(binomialSum I N a b T i).val, fun v =>
      ((I.ext.headDefined Heads.binomial.sym [N, i v] ∧
        ∃ j, I.toInt? (-1 * 2 * v) = some j ∧ (j < 0 → a ≠ 0)) ∧
        ∃ j, I.toInt? (2 * v) = some j ∧ (j < 0 → b ≠ 0)) ∧
      I.tanDefined (e + f * x) ∧ ∃ j, I.toInt? (2 * v) = some j ∧ (j < 0 → T ≠ 0)⟩
  obtain ⟨r0, r1, r2⟩ := binomial_even_odd hS (g₀ := term (2 * ·))
    (g₁ := term (2 * · + 1)) (b * T * a⁻¹) N
    (b₀ := N * P.pow 2 (-1)) (b₁ := (N + -1 * 1) * P.pow 2 (-1)) ((N : ℚ) * 2⁻¹)
    (((N : ℚ) + -1 * 1) * 2⁻¹) (by rw [hi]; push_cast; ring) (by rw [hi]; push_cast; ring)
    (by linarith) (by linarith)
    (fun k => by
      obtain ⟨⟨hd, hp⟩, hv⟩ := binomial_term hB ha b T N k (2 * k) (by push_cast; rfl)
      exact ⟨⟨hd, hTan, hp⟩, hv⟩)
    (fun k => by
      obtain ⟨⟨hd, hp⟩, hv⟩ := binomial_term hB ha b T N k (2 * k + 1) (by push_cast; rfl)
      exact ⟨⟨hd, hTan, hp⟩, hv⟩)
  have pa := L.pow_eq_of_zpow_eq (v := a) (e := (N : 𝕜)) N ha (by push_cast; rfl) (zpow_natCast a N)
  have pB := L.pow_eq_of_zpow_eq (v := a + b * T) (e := (N : 𝕜)) N h4 (by push_cast; rfl) (zpow_natCast _ N)
  have paInv := L.pow_eq_of_zpow_eq (v := a) (e := -1 * 1) (-1) ha (by push_cast; ring) (zpow_neg_one a)
  have hBinomial : (a + b * T) ^ N = a ^ N * (1 + b * T * a⁻¹) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨⟨⟨⟨hSec, hm⟩, pa.1, h0, r0⟩, ⟨⟨⟨hSec, hm⟩, hTan⟩, ⟨pa.1, .inr paInv.1⟩, h0, r1⟩⟩, ?_⟩
  rw [pa.2, pB.2, paInv.2, hBinomial, r2]
  dsimp only [term, binomialSum, Heads.finiteSum, Heads.binomial]
  generalize I.ext.bind _ _ [0, (N : 𝕜) * P.pow 2 (-1)] = evenSum
  generalize I.ext.bind _ _ [0, ((N : 𝕜) + -1 * 1) * P.pow 2 (-1)] = oddSum


  ring

/-- Instance: `a = b = f = m = 1`, `n = 2`, and `e = x = 0`. -/
theorem rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads, Heads.finiteSum, Heads.binomial],
      fun E hE => rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.finiteSum (by simp [rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads]) _ rfl) (hE Heads.binomial (by simp [rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads]) _ rfl)⟩

/-- Instance: `a = b = f = m = 1`, `n = 2`, and `e = x = 0`. -/
theorem rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads, Heads.finiteSum, Heads.binomial],
      fun E hE => rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.finiteSum (by simp [rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads]) _ rfl) (hE Heads.binomial (by simp [rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion.heads]) _ rfl)⟩

end OSR.Rubi
