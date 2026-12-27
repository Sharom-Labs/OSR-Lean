module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Splitting a cosine power with scaled sine and a power of linear sine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The split at arbitrary orders; the constant divisor `a` must be nonzero. -/
def rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion with
  id := "integration.rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0)] }

theorem rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions.conditions rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions.body rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  have H6 := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hg := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H8)).1
  have H4 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow
      (g * I.cos (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (d * I.sin
      (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := d * I.sin (e + f * x)) (e := n + 2) (r := P.pow (d * I.sin
      (e + f * x)) n * (d * I.sin (e + f * x)) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨hp2.1, H9⟩, hp3.1⟩, ⟨⟨hp2.1, hp4.1⟩, hp3.1⟩, ⟨hp2.1, hp5.1⟩, H10⟩, ⟨⟨H6, mul_ne_zero
      (pow_ne_zero _ (H6)) (H4)⟩, mul_ne_zero (pow_ne_zero _ (H6)) (pow_ne_zero _ (H4))⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) p * P.pow (d * I.sin
      (e + f * x)) n * P.pow (a + b * I.sin (e + f * x)) m)) / I.cos (e + f * x) ^ 2)
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (a + b * X2) m = X5 at *
  field_simp
  ring

theorem rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
