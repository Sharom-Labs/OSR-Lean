module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRule021SecPowerTimesTanPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRule022SecPowerTimesTanPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRule023SecPowerTimesTanPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRule024SecPowerTimesTanPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules001To005OfSinPowerAndTanPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules009To010OfSinPowerAndTanPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules011To012OfSinPowerAndTanPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules013To016OfTanPowerByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules017To018OfSecPowerAndTanPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules019To020OfSecPowerAndTanPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules025To034ByReduction -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.0.2: an identity between the integrands -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.conditions rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.result rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨N, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hF
  have q1 := L.pow.ne_zero _ _ h1
  have t0 := L.pow.ne_zero _ _ h3
  obtain ⟨a0, s0⟩ := mul_ne_zero_iff.1 q1
  have c0 := L.fn.tan_ne _ h2
  have d1 : P.powDefined (a * I.sin (e + f * x)) (m + N) := L.pow.shift_defined _ _ N h1
  have y0 := zpow_ne_zero N a0
  have z0 := zpow_ne_zero N c0
  rw [L.pow.pow_add_int _ _ _ q1, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.fn.tan_eq]
  refine ⟨⟨d1, L.pow.int_defined _ N c0, z0⟩, ⟨L.pow.int_defined _ N a0, y0⟩, ?_⟩
  rw [mul_zpow, mul_zpow, inv_zpow]
  generalize P.pow (a * I.sin (e + f * x)) m = X
  generalize a ^ N = Y at *
  generalize I.cos (e + f * x) ^ N = Z at *
  field_simp

theorem rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting_holds_complex : rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
