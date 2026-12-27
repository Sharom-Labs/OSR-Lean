module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.InverseFunctionPowers
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Substitute `ln(c x)` with the actual power domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A noninteger real order is valid: definedness of `x^m` then forces `x > 0`. -/
def rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithoutRealOrderTest : CalculusRule :=
  { rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution with
    id := "integration.rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithoutRealOrderTest"
    conditions := []
    offCutComplex := [] }

theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithoutRealOrderTest_holds_real : CalculusRule.HoldsForAllExponents rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithoutRealOrderTest .real :=
  substitutionHoldsForAllExponents_of_constant_factor_near (by decide) fun env _ => by
    refine ⟨((env "c") ^ ((env "m") + 1))⁻¹, fun v => Real.log ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithoutRealOrderTest, rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_ln_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow,
          RealRule.real_interpretation_function_values,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    rw [show FieldInterpretation.real.ln = Real.log from rfl] at hF₀ ⊢
    obtain ⟨k₁, k₂, k₃⟩ := hF₀
    have hc : (env "c") ≠ 0 := left_ne_zero_of_mul k₂.ne'
    have hv : v ≠ 0 := right_ne_zero_of_mul k₂.ne'
    have h1 : (∃ k : ℤ, env "m" + 1 = k) ∨ 0 < env "c" := by
      rcases k₁ with hv' | ⟨_, hm⟩
      · exact Or.inr (pos_of_mul_pos_left k₂ hv'.le)
      · exact Or.inl (hm.imp' (· + 1) fun k h => by push_cast; rw [h])
    have r := RealRule.rpow_ne_zero h1 hc
    have e : Real.exp (((env "m") + 1) * Real.log ((env "c") * v)) = (env "c") ^ ((env "m") + 1) *
        (v ^ (env "m") * v) := by
      rw [mul_comm, ← Real.rpow_def_of_pos k₂, ← Real.rpow_add_one hv]
      rcases h1 with hi | hc'
      · exact RealRule.mul_rpow_of_int_exponent hi
      · exact Real.mul_rpow hc'.le (pos_of_mul_pos_right k₂ hc'.le).le
    refine ⟨⟨k₂, rfl⟩, fun E hE hx => ?_, k₃, _,
      (Real.hasStrictDerivAt_log k₂.ne').comp v ((hasStrictDerivAt_id v).const_mul (env "c")), ?_,
          ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "m" (by decide) (by decide)]
      exact ⟨⟨RealRule.pos_or_ne_zero_and_int h1 hc, r⟩, rfl⟩
    · simp [hc, hv]
    · rw [e]
      generalize (env "c") ^ ((env "m") + 1) = C at r ⊢
      generalize ((env "a") + (env "b") * Real.log ((env "c") * v)) ^ (env "p") = T
      field_simp

/-- Positive real scaling never wraps the argument, so it allows every complex order. -/
def rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition : CalculusRule := {rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution with
  id := "integration.rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .ne (.var "c") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.var "x")]}

def rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition.heads : List HeadSemantics := []

theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition.heads rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => substitutionHoldsForAllExponents_of_constant_factor_near (by decide) fun env H₀ => by
      have L := InterpretationLaws.complex_away_from_log_cut E
      have c1 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      have hp : (∃ m : ℤ, env "m" = m) ∨ ∃ c : ℝ, 0 < c ∧ env "c" = c := by
        rcases c1 with hm | hpos
        · exact Or.inl (by simpa [ConditionHolds, TermIsDefined, exprValue] using hm)
        · have hc := hpos.2.2
          exact Or.inr ⟨(env "c").re, by simpa [exprValue] using hc.2.2,
            Complex.ext rfl (by simpa [exprValue] using hc.2.1)⟩
      refine ⟨((env "c") ^ (env "m" + 1))⁻¹, fun v => Complex.log (env "c" * v), fun v hF => ?_⟩
      have hF := hF.self_of_nhds
      simp only [L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
      simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionWithComplexScalingCondition, rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, variableExpression, TermIsDefined, exprValue, Expr.closed,
        Toolkit.productExpression, powerExpression,
        aPlusBTimesExpression, logarithmOfCTimesX,
        mPlusOneExpression] at hF ⊢
      obtain ⟨-, h1, h2⟩ := hF
      have h0 := Complex.slitPlane_ne_zero h1
      have hc := left_ne_zero_of_mul h0
      have hv := right_ne_zero_of_mul h0
      have hC : env "c" ^ (env "m" + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hc)
      have hmul : (env "c" * v) ^ (env "m" + 1) = env "c" ^ (env "m" + 1) * v ^ (env "m" + 1) := by
        rcases hp with ⟨m, hm⟩ | ⟨c, hc', hc''⟩
        · rw [hm, show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; rfl]
          simp only [Complex.cpow_intCast, mul_zpow]
        · rw [hc'']
          apply Complex.mul_cpow
          simpa [Complex.arg_ofReal_of_nonneg hc'.le] using
            (show v.arg ∈ Set.Ioc (-Real.pi) Real.pi from ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩)
      refine ⟨⟨h1, rfl⟩, fun F hE hx => ?_, h2, _,
        (Complex.hasStrictDerivAt_log h1).comp v ((hasStrictDerivAt_id v).const_mul _), ?_, ?_⟩
      · rw [hE "c" (by decide) (by decide), hE "m" (by decide) (by decide)]
        refine ⟨⟨?_, hC⟩, rfl⟩
        rcases hp with ⟨m, hm⟩ | ⟨c, hc', hc''⟩
        · exact .inr ⟨hc, m + 1, by rw [hm]; push_cast; rfl⟩
        · rw [hc'']
          exact .inl (by simp [Complex.slitPlane, hc'])
      · simp [hc, hv]
      · have e : Complex.exp ((env "m" + 1) * Complex.log (env "c" * v)) =
            env "c" ^ (env "m" + 1) * (v ^ (env "m") * v) := by
          rw [mul_comm, ← Complex.cpow_def_of_ne_zero h0, hmul, Complex.cpow_add _ _ hv, Complex.cpow_one]
        change v ^ (env "m") * (powerAwayFromLogCut E).pow (env "a" + env "b" * Complex.log (env "c" * v))
          (env "p") = (env "c" ^ (env "m" + 1))⁻¹ *
            (Complex.exp ((env "m" + 1) * Complex.log (env "c" * v)) * _ * _)
        rw [e]
        generalize (powerAwayFromLogCut E).pow _ _ = T
        generalize env "c" ^ (env "m" + 1) = C at hC ⊢
        field_simp

end OSR.Rubi
