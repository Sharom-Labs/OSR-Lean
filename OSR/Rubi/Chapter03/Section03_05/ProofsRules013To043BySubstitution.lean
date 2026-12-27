module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: substitutions for any function of a logarithm or of a root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 3.5 #44, for both domains. -/
theorem rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) : SubstitutionHoldsForAllExponents I P "x" rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.conditions
    rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.body rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.result rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.integrals rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ?_
  simp [rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, K.pow_neg_one, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "n" = n at *
  obtain ⟨a0, n0⟩ := hcs
  have x0 : ∀ v, P.powDefined v n → v ≠ 0 := fun v h => K.ne_zero _ _ h
  have w := hF.self_of_nhds
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => I.ln (a * P.pow v n)) (n * v⁻¹) v := hF.mono fun v w =>
    (hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul a (log_deriv_pow K
      ((hasDerivAt_id' v).congr_deriv (mul_inv_cancel₀ (x0 v w.1.1.1)).symm) w.1.1.1)) w.1.1.2).congr_deriv rfl
  refine ⟨hF.mono fun v w => w.1.1, n⁻¹, n * t⁻¹, hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd
    (continuousAt_const.mul (continuousAt_inv₀ (x0 t w.1.1.1))), mul_ne_zero n0 (inv_ne_zero (x0 t w.1.1.1)),
    hF.mono fun v w => w.1.2, ?_, fun Φ v => ⟨.inl n0, .inl rfl⟩⟩
  field_simp

/-- RUBI 3.5 #39, for both domains. -/
theorem rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) : SubstitutionHoldsForAllExponents I P "x" rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.conditions
    rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.body rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.result rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.integrals rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ?_
  simp [rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, K.pow_neg_one, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨k, hk⟩, n0, e0⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have w := hF.self_of_nhds
  have hi : ∀ v, P.powDefined (d + e * v) (k : 𝕜)⁻¹ → P.pow (d + e * v) (k : 𝕜)⁻¹ ^ k = d + e * v := fun v h => by
    rw [← (L.alg.mul_int _ _ k h).2, inv_mul_cancel₀ n0, K.pow_one]
  have hz : ∀ v, P.powDefined (d + e * v) (k : 𝕜)⁻¹ → P.pow (d + e * v) (k : 𝕜)⁻¹ ≠ 0 := fun v => L.alg.ne_zero _ _
  have h2 : ∀ y : 𝕜, P.pow y (k + -1) = y ^ (k - 1) := fun y => by
    rw [← K.pow_int]
    push_cast
    rw [sub_eq_add_neg]
  have h3 : ∀ y : 𝕜, y ≠ 0 → P.powDefined y (k + -1) := fun y h => by
    have := K.int_defined y (k - 1) h
    push_cast at this
    rwa [sub_eq_add_neg] at this
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => P.pow (d + e * v) (k : 𝕜)⁻¹)
      ((k : 𝕜)⁻¹ * e * P.pow (d + e * v) (k : 𝕜)⁻¹ * (d + e * v)⁻¹) v := hF.mono fun v w =>
    (K.hasDerivAt_affine_pow_div w.1.1.2).congr_deriv (by rw [div_eq_mul_inv])
  have y0 := K.ne_zero _ _ w.1.1.2
  have ha : ContinuousAt (fun v => d + e * v) t := by fun_prop
  refine ⟨hF.mono fun v w => w.1.1, k * e⁻¹, _, hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd
    ((continuousAt_const.mul hd.self_of_nhds.continuousAt).mul (ha.inv₀ y0)), ?_,
    hF.mono fun v w => ⟨⟨h3 _ (hz v w.1.1.2), w.1.2⟩, w.2.1.2, w.2.2⟩, ?_, fun Φ v => ⟨.inl e0, .inl rfl⟩⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero n0) e0) (hz t w.1.1.2)) (inv_ne_zero y0)
  · have h4 := hi t w.1.1.2
    have h5 := hz t w.1.1.2
    rw [h2]
    generalize P.pow (d + e * t) (k : 𝕜)⁻¹ = z at *
    generalize I.ext.fn "f" [z] = f0, I.ln (I.ext.fn "g" [z]) = g0 at *
    rw [← h4, zpow_sub_one₀ h5]
    field_simp
end

/-- RUBI 3.5 #44, over ℝ. -/
theorem rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution_holds_real : rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.HoldsForAllExponentsWithHeads rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.heads], fun E _ => rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- RUBI 3.5 #44, off the branch cut. -/
theorem rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution_holds_complex : rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.HoldsForAllExponentsWithHeads rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 3.5 #39, over ℝ. -/
theorem rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution_holds_real : rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.heads], fun E _ => rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

/-- RUBI 3.5 #39, over ℂ. -/
theorem rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution_holds_complex : rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.heads], fun E _ => rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
