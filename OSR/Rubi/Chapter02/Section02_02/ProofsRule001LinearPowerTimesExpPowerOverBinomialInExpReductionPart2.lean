module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_02.StatedRule001
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_02.ProofsRule001LinearPowerTimesExpPowerOverBinomialInExpReduction
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.2: integration by parts with a logarithm that is real everywhere -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 2.2 #1, also where `1 + b (F ^ (g (e + f x))) ^ n/a` is negative. -/
theorem rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionRealForm_holds_real : rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionRealForm.HoldsForAllExponentsWithHeads rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A := PowerAlgebraLaws.real_with_heads E
    have C := TrigAndExpLaws.realWithHeads E
    have B := ExponentialBaseLaws.real E
    simp [rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and,
      -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
    obtain ⟨ha, hb, hf, hg, hn, h1⟩ := hcs
    have hX : IsExponentialBase _ _ F := Section02_02.isExponentialBase_of_eventually_linear_exponent_defined B hf hg (hF.mono fun _ h => h.1.2.1)
    have hL := B.ln_ne _ hX.1 h1
    have hz : ∀ W : ℝ, a + b * W ≠ 0 → 1 + b * W * a⁻¹ ≠ 0 := fun W h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨(A.pow_eq_pow_mul_pow_mul_zpow K 1 0 (-1) (m + -1) h.1.1 h.1.1 (by push_cast; ring)).1,
      ⟨h.1.2, .inl ha⟩, hz _ (h.2.2.elim id (K.ne_zero _ _))⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · filter_upwards [hF] with v h
      simp [h.1, hX.1, ha, hb, hf, hg, hn, hL, hz _ (h.2.2.elim id (K.ne_zero _ _))]
    · have h0 := hF.self_of_nhds
      have hZ := hz _ (h0.2.2.elim id (K.ne_zero _ _))
      exact Section02_02.hasDerivAt_parts_log_one_add_exponential K C B ha hb hf hg hn h1 hX h0.1.1 h0.1.2.2 hZ (Real.hasDerivAt_log hZ) hΦ⟩

/-- RUBI 2.2 #1, also where `1 + b (F ^ (g (e + f x))) ^ n/a` is negative. -/
theorem rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyRealForm_holds_real : rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyRealForm.HoldsForAllExponentsWithHeads rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A := PowerAlgebraLaws.real_with_heads E
    have C := TrigAndExpLaws.realWithHeads E
    have B := ExponentialBaseLaws.real E
    simp [rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and,
      -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
    obtain ⟨ha, hb, hf, hg, hn, h1⟩ := hcs
    have hX : IsExponentialBase _ _ F := Section02_02.isExponentialBase_of_eventually_linear_exponent_defined B hf hg (hF.mono fun _ h => h.1.2.1)
    have hL := B.ln_ne _ hX.1 h1
    have hz : ∀ W : ℝ, a + b * W ≠ 0 → 1 + b * W * a⁻¹ ≠ 0 := fun W h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨(A.pow_eq_pow_mul_pow_mul_zpow K 1 0 (-1) (m + -1) h.1.1 h.1.1 (by push_cast; ring)).1,
      ⟨h.1.2, .inl ha⟩, hz _ (h.2.2.elim id (K.ne_zero _ _))⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · filter_upwards [hF] with v h
      simp [h.1, hX.1, ha, hb, hf, hg, hn, hL, hz _ (h.2.2.elim id (K.ne_zero _ _))]
    · have h0 := hF.self_of_nhds
      have hZ := hz _ (h0.2.2.elim id (K.ne_zero _ _))
      exact Section02_02.hasDerivAt_parts_log_one_add_exponential K C B ha hb hf hg hn h1 hX h0.1.1 h0.1.2.2 hZ (Real.hasDerivAt_log hZ) hΦ⟩

end OSR.Rubi
