module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: rules that split into two integrals -/

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `A (f + g L)/x = f (A/x) + g (L A/x)`. -/
theorem rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.conditions rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.body rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.result
      rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, Defined] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    · filter_upwards [hF] with w hw
      simp only [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, Defined] at hw ⊢
      exact ⟨⟨hw.1.2.2.2, hw.1.1⟩, hw.2⟩
  · exact Eventually.of_forall fun _ => by simp [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, Defined]
  · simp only [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.integrals.map (·.1)) Φ "x" w)
        rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.result) = fun w => env "f" * Φ "I1" w + env "g" * Φ "I2" w := by
      funext w
      simp [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, eval]
    ring

theorem rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_real_integer_exponents : rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.Holds .real := rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_complex_integer_exponents : rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.Holds .complex := rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.conditions rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.body
      rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.result rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g, env "h" = h, env "i" = i₀, env "j" = j, env "m" = m at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_real : rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.HoldsForAllExponents .real := rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_of_laws InterpretationLaws.real

theorem rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_complex : rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
