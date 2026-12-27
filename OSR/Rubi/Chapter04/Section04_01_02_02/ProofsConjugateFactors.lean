module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule006CosPowerTimesSinPowerTimesLinearInSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule016CosPowerTimesTwoPowersOfLinearInSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules001To002WithPowersOfCosAndLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules003To005OfCosPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules007To008OfCosPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules012To014OfCosPowerAndTwoPowersOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules017To018OfCosPowerAndTwoPowersOfLinearInSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules019To022OfCosPower -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.2.2: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.conditions rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.body rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.result rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  obtain ⟨hC, hS⟩ := hF
  have S0 := L.pow.ne_zero _ _ hS
  have d0 := left_ne_zero_of_mul S0
  have hS1 : P.powDefined (d * I.sin (e + f * x)) (n + 1) := by
    have := L.pow.shift_defined _ _ 1 hS
    rwa [Int.cast_one] at this
  refine ⟨⟨⟨hC, hS⟩, hC, hS1⟩, d0, ?_⟩
  have e1 : P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) n * (d * I.sin (e + f * x)) := by
    have := L.pow.pow_add_int (d * I.sin (e + f * x)) n 1 S0
    rwa [Int.cast_one, zpow_one] at this
  rw [e1]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (I.cos (e + f * x)) p = Y
  field_simp

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
