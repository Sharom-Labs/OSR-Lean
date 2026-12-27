module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
public import OSR.Toolkit.ExponentialRules
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmWeights

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: the substitution `y = ln(c x ^ n)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 3.1.2 #2, where the logarithm is differentiable. -/
theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.conditions rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.body rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.result rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.integrals rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨hb, hc, hn⟩ := hcs
  have hp := hF.mono fun v h => h.1.1.1
  have hl := hF.mono fun v h => h.1.1.2
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨fun _ => (b * n)⁻¹, _, _, ((hasStrictDerivAt_ln_mul_pow K L hp hl).const_mul b).const_add a, by simp [hb, hn, ht],
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ⟨⟨h.1.1, rfl⟩, h.1.2, .inl ⟨hb, hn⟩, rfl⟩⟩
  field_simp


theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution_holds_real : rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.HoldsForAllExponentsWithHeads rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.heads], fun E _ => rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution_holds_complex : rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.HoldsForAllExponentsWithHeads rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 3.1.2 #10, where the logarithm is differentiable. -/
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I)
    (hE : ∀ u, I.lnDefined u → IsExponentialBase I P u) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.conditions rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.result rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.integrals rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d, env "m" = m at *
  obtain ⟨hc, hn⟩ := hcs
  have hp := hF.mono fun v h => h.2.1.1
  have hl := hF.mono fun v h => h.2.1.2
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0.2.1.1
  have hdt := K.ne_zero _ _ h0.1
  have hd := left_ne_zero_of_mul hdt
  have hX := fun v (h : I.lnDefined (c * P.pow v n)) => (hE _ h).2 ((m + 1) * n⁻¹)
  have hW : HasDerivAt (fun v => P.pow (d * v) (m + 1)) ((m + 1) * P.pow (d * t) (m + 1) * t⁻¹) t :=
    (hasDerivAt_pow_of_hasDerivAt K ((hasDerivAt_id' t).const_mul d) (K.defined_add_one h0.1)).congr_deriv (by
      field_simp)
  refine ⟨_, _, _, hasStrictDerivAt_ln_mul_pow K L hp hl, by simp [hn, ht],
    hasDerivAt_weight_div_pow_eq_zero K A (d * n) hW (hasDerivAt_const_mul_pow K c h0.2.1.1) (hX t h0.2.1.2).1
      (inv_mul_cancel_right₀ hn _), ?_, hF.mono fun v h => ⟨⟨h.2.1, rfl⟩, ⟨.inl hn, h.2.2⟩,
        ⟨K.defined_add_one h.1, ⟨h.2.1.1, .inl hn, (hX v h.2.1.2).1⟩,
          .inl ⟨⟨hd, hn⟩, A.ne_zero _ _ (hX v h.2.1.2).1⟩⟩, rfl⟩⟩
  have h1 := A.ne_zero _ _ (hX t h0.2.1.2).1
  rw [mul_comm ((m + 1) * n⁻¹) (I.ln _), ← (hX t h0.2.1.2).2, K.pow_add_one m hdt]
  generalize P.pow (c * P.pow t n) ((m + 1) * n⁻¹) = r at h1 ⊢
  field_simp


theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_real : rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (LogDerivativeLaws.real_with_heads E) (isExponentialBase_of_ln_real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_complex : rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E) (isExponentialBase_of_ln_complexAwayFromLogCut E)

end OSR.Rubi
