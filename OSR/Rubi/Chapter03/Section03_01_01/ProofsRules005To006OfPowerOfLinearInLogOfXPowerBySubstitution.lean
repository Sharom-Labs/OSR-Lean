module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_01.StatedRules001To006
public import OSR.Toolkit.ExponentialRules
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmWeights

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: the substitution `y = ln(c x ^ n)` with a constant factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 3.1.1 #5, where the logarithm is differentiable. -/
theorem rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I)
    (hE : ∀ u, I.lnDefined u → IsExponentialBase I P u) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.conditions rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.body rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.result rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.integrals rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨-, k, hk⟩, hc, hn⟩ := hcs
  replace hk : n⁻¹ = k := (I.toInt?_eq _ _).1 hk
  have hp := hF.mono fun v h => h.1.1
  have hl := hF.mono fun v h => h.1.2
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0.1.1
  have hq : P.powDefined c n⁻¹ := by
    rw [hk]
    exact K.int_defined c k hc
  have h1 := A.ne_zero _ _ hq
  refine ⟨fun _ => (n * P.pow c n⁻¹)⁻¹, _, _, hasStrictDerivAt_ln_mul_pow K L hp hl, by simp [hn, ht],
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ⟨⟨h.1, rfl⟩, ⟨.inl hn, h.2⟩, ⟨⟨.inl hn, hq⟩, .inl ⟨hn, h1⟩⟩, rfl⟩⟩
  have h2 : I.exp (I.ln (c * P.pow t n) * n⁻¹) = P.pow c n⁻¹ * t := by
    rw [← ((hE _ h0.1.2).2 n⁻¹).2, hk, K.pow_int, K.pow_int, mul_zpow,
      ← (A.mul_int t n k h0.1.1).2, ← hk, mul_inv_cancel₀ hn, K.pow_one]
  rw [h2]
  generalize P.pow c n⁻¹ = r at h1 ⊢
  field_simp


theorem rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution_holds_real : rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (LogDerivativeLaws.real_with_heads E) (isExponentialBase_of_ln_real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution_holds_complex : rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E) (isExponentialBase_of_ln_complexAwayFromLogCut E)

/-- RUBI 3.1.1 #6, where the logarithm is differentiable. -/
theorem rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I)
    (hE : ∀ u, I.lnDefined u → IsExponentialBase I P u) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.conditions rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.body rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.result rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.integrals rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨hc, hn⟩ := hcs
  have hp := hF.mono fun v h => h.1.1
  have hl := hF.mono fun v h => h.1.2
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0.1.1
  have hX := fun v (h : I.lnDefined (c * P.pow v n)) => (hE _ h).2 n⁻¹
  refine ⟨_, _, _, hasStrictDerivAt_ln_mul_pow K L hp hl, by simp [hn, ht],
    hasDerivAt_weight_div_pow_eq_zero K A (w := 1) n (by simpa [ht] using hasDerivAt_id' t) (hasDerivAt_const_mul_pow K c h0.1.1)
      (hX t h0.1.2).1 (inv_mul_cancel₀ hn), ?_, hF.mono fun v h => ⟨⟨h.1, rfl⟩, ⟨.inl hn, h.2⟩,
        ⟨⟨h.1.1, .inl hn, (hX v h.1.2).1⟩, .inl ⟨hn, A.ne_zero _ _ (hX v h.1.2).1⟩⟩, rfl⟩⟩
  have h1 := A.ne_zero _ _ (hX t h0.1.2).1
  rw [← (hX t h0.1.2).2]
  generalize P.pow (c * P.pow t n) n⁻¹ = r at h1 ⊢
  field_simp


theorem rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution_holds_real : rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (LogDerivativeLaws.real_with_heads E) (isExponentialBase_of_ln_real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution_holds_complex : rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.HoldsForAllExponentsWithHeads rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E) (isExponentialBase_of_ln_complexAwayFromLogCut E)

end OSR.Rubi
