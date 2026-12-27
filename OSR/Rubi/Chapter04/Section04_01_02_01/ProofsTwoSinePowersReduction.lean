module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules091To092OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction, rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨_, _, _, _, _, _, _, hmn, _, _, _, hf, _, hd, _⟩ := hc
  let A := a + b * I.sin (e + f * x)
  let B := c + d * I.sin (e + f * x)
  have hA := L.pow.ne_zero _ _ hF.1
  have hB := L.pow.ne_zero _ _ hF.2
  have hAm2 : P.powDefined A (m + -1 * 2) := by
    simpa [neg_one_mul] using (L.powDefined_add_int_iff (-2)).2 hF.1
  have hBn1 : P.powDefined B (n + -1 * 1) := by
    simpa [neg_one_mul] using (L.powDefined_add_int_iff (-1)).2 hF.2
  have hAm1 : P.powDefined A (m + -1 * 1) := by
    simpa [neg_one_mul] using (L.powDefined_add_int_iff (-1)).2 hF.1
  refine ⟨⟨hAm2, hBn1⟩, ⟨⟨⟨hAm1, hF.2⟩, mul_ne_zero hf hmn⟩, mul_ne_zero hd hmn⟩, ?_⟩
  have hshiftA₁ : P.pow A (m + -1 * 1) = P.pow A (m + -1 * 2) * A := by
    rw [show m + -1 * 1 = (m + -1 * 2) + ((1 : ℤ) : 𝕜) by push_cast; ring,
      L.pow.pow_add_int _ _ _ hA, zpow_one]
  have hshiftA₂ : P.pow A m = P.pow A (m + -1 * 2) * A ^ 2 := by
    conv_lhs => rw [show m = (m + -1 * 2) + ((2 : ℤ) : 𝕜) by push_cast; ring]
    rw [L.pow.pow_add_int _ _ _ hA, zpow_ofNat]
  have hshiftB : P.pow B n = P.pow B (n + -1 * 1) * B := by
    conv_lhs => rw [show n = (n + -1 * 1) + ((1 : ℤ) : 𝕜) by push_cast; ring]
    rw [L.pow.pow_add_int _ _ _ hB, zpow_one]
  rw [show m + -1 * 1 + -1 = m + -1 * 2 by ring, show n + -1 = n + -1 * 1 by ring]
  rw [show a + b * I.sin (e + f * x) = A from rfl, show c + d * I.sin (e + f * x) = B from rfl,
    hshiftA₁, hshiftA₂, hshiftB]
  generalize P.pow A (m + -1 * 2) = U, P.pow B (n + -1 * 1) = V
  have hs := L.fn.sq (e + f * x)
  dsimp [A, B]
  generalize I.sin (e + f * x) = S, I.cos (e + f * x) = C at hs ⊢
  field_simp
  have hC : C ^ 2 = 1 - S ^ 2 := by linear_combination hs
  ring_nf
  rw [hC]
  ring

/-- Instance: `a=2, b=d=f=m=n=1, c=3, e=x=0`. -/
theorem rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

/-- Instance: `a=2, b=d=f=m=n=1, c=3, e=x=0`. -/
theorem rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
