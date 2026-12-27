module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRule039
import OSR.Toolkit.MonomialPower
import OSR.Toolkit.ReductionFormula

@[expose] public section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the positive square scale together when taking the power. -/
def rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale : CalculusRule := { rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewriting with
  id := "integration.rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale"
  result := .app2 .mul (.pow (.pow (.var "g") (.int 2)) (.var "p")) (.var "I1")
  conditions := [] }

private theorem secant_reciprocal_with_unsplit_scale {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale.conditions rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale.body rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale.result rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale, rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨⟨hsec, hs⟩, hA⟩ := hF
  have hc0 := L.fn.sec_ne _ hsec
  have hg0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hs)
  have hg := PowerHasValue.of (Mo.sq p (u := g) hg0)
  have hc := (Mo.mul (Mo.inv (PowerHasValue.of hs)) hg).congr
    (show g * I.cos (e + f * x) = (g * (I.cos (e + f * x))⁻¹)⁻¹ * g ^ 2 by field_simp)
  refine ⟨⟨hA, hc.1, L.pow_ne hc.1⟩, hg.1, ?_⟩
  rw [hc.2]
  have hneg := L.pow_ne hg.1
  have hsn := L.pow_ne hs
  field_simp

theorem rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale_holds_real :
    rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinWithUnsplitScale.HoldsForAllExponents .real :=
  secant_reciprocal_with_unsplit_scale InterpretationLaws.real MonomialLaws.real

end OSR.Rubi
