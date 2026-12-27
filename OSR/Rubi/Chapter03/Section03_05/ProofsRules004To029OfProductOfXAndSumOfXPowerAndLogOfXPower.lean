module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules004To044AndUnreleasedRules041To043
public import OSR.Toolkit.BranchCutShapes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: rules with `a x^m + b ln(c x^n)^q` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {a b c m n q t : 𝕜}

/-- The derivative of `ln (c x ^ n)`. -/
theorem Section03_05.deriv_ln_power (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (hn : P.powDefined t n)
    (hl : I.lnDefined (c * P.pow t n)) : HasDerivAt (fun x => I.ln (c * P.pow x n)) (n * t⁻¹) t :=
  hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul c (log_deriv_pow K
    ((hasDerivAt_id' t).congr_deriv (mul_inv_cancel₀ (K.ne_zero _ _ hn)).symm) hn)) hl

/-- The derivative of `a x ^ m + b ln (c x ^ n) ^ q`. -/
theorem Section03_05.deriv_power_add_ln (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (hm : P.powDefined t m) (hn : P.powDefined t n)
    (hl : I.lnDefined (c * P.pow t n)) (hq : P.powDefined (I.ln (c * P.pow t n)) q) :
    HasDerivAt (fun x => a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q)
      ((a * m * P.pow t m + b * n * q * P.pow (I.ln (c * P.pow t n)) (q - 1)) * t⁻¹) t := by
  refine (((K.deriv t m hm).const_mul a).fun_add
    (((K.deriv _ q hq).comp t (deriv_ln_power K L hn hl)).const_mul b)).congr_deriv ?_
  rw [K.pow_sub_one m (K.ne_zero _ _ hm)]
  field_simp
end

/-- `a x ^ m + b ln (c x ^ n) ^ q` is not constant near any point. -/
theorem Section03_05.hasNonzeroDerivativeNear_power_add_ln {E : HeadInterpretation ℂ} {a b c m n q t : ℂ} (hb : b ≠ 0) (hn : n ≠ 0) (hq : q ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (powerAwayFromLogCut E).powDefined v m ∧ (powerAwayFromLogCut E).powDefined v n ∧
      (complexAwayFromLogCut E).lnDefined (c * (powerAwayFromLogCut E).pow v n) ∧
        (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) :
    HasNonzeroDerivativeNear t fun v => a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have L := LogDerivativeLaws.complex_away_from_log_cut E
  have A := PowerAlgebraLaws.complex_away_from_log_cut E
  have hD := h.mono fun v w => deriv_power_add_ln (a := a) (b := b) K L w.1 w.2.1 w.2.2.1 w.2.2.2
  refine .of_not_eventually_const (hD.mono fun _ w => w.differentiableAt) fun hc => ?_
  have step : ∀ {f f' : ℂ → ℂ}, (∀ᶠ v in 𝓝 t, HasDerivAt f (f' v) v) → (∀ᶠ v in 𝓝 t, f v = f t) →
      ∀ᶠ v in 𝓝 t, f' v = 0 := fun hf hc => by
    filter_upwards [hf, eventually_eventually_nhds.2 hc] with v h1 h2
    exact h1.unique ((hasDerivAt_const v _).congr_of_eventuallyEq h2)
  have h1 : ∀ᶠ v in 𝓝 t, a * m * (powerAwayFromLogCut E).pow v m +
      b * n * q * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) (q - 1) = 0 := by
    filter_upwards [step hD hc, h] with v h1 w
    exact (mul_eq_zero.1 h1).resolve_right (inv_ne_zero (K.ne_zero _ _ w.1))
  have h2 := step (h.mono fun v w => deriv_power_add_ln (a := a * m) (b := b * n * q) K L w.1 w.2.1 w.2.2.1
    (by simpa [sub_eq_add_neg] using K.shift_defined _ _ (-1) w.2.2.2)) (h1.mono fun v w => w.trans h1.self_of_nhds.symm)
  have h3 : ∀ᶠ v in 𝓝 t, m * (complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n) = (q - 1) * n := by
    filter_upwards [h1, h2, h] with v h1 h2 w
    have x0 := K.ne_zero _ _ w.1
    have l0 := K.ne_zero _ _ w.2.2.2
    have p0 := A.ne_zero _ _ w.2.2.2
    have h2 := (mul_eq_zero.1 h2).resolve_right (inv_ne_zero x0)
    rw [K.pow_sub_one _ l0] at h1 h2
    rw [K.pow_sub_one _ l0] at h2
    have h4 : b * n * q * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q *
        (m * (complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n) - (q - 1) * n) = 0 := by
      field_simp at h1 h2
      linear_combination (m * (complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n) ) * h1 - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hn) hq) p0))
  have h4 := (step (h.mono fun v w => (deriv_ln_power K L w.2.1 w.2.2.1).const_mul m)
    (h3.mono fun v w => w.trans h3.self_of_nhds.symm)).self_of_nhds
  have w := h.self_of_nhds
  have m0 : m = 0 := (mul_eq_zero.1 h4).resolve_right (mul_ne_zero hn (inv_ne_zero (K.ne_zero _ _ w.1)))
  have h5 := h1.self_of_nhds
  rw [K.pow_sub_one _ (K.ne_zero _ _ w.2.2.2), m0] at h5
  simp [hb, hn, hq, A.ne_zero _ _ w.2.2.2, K.ne_zero _ _ w.2.2.2] at h5

/-- The cuts of `ln (a x ^ m + b ln (c x ^ n) ^ q)`: those of the inner and of the outer logarithm. -/
theorem Section03_05.branchCutsAreThin_power_add_ln {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr}
    (h1 : [((.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) : Expr)].all (cutIsThinByShape cs "x" F) = true)
    (h2 : ∀ env : String → ℂ, (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) →
      env "b" ≠ 0 ∧ env "n" ≠ 0 ∧ env "q" ≠ 0)
    (h3 : ∀ env : String → ℂ, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env F →
      (powerAwayFromLogCut E).powDefined (env "x") (env "m") ∧ (powerAwayFromLogCut E).powDefined (env "x") (env "n") ∧
        (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).ln (env "c" * (powerAwayFromLogCut E).pow (env "x") (env "n"))) (env "q")) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F
      [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))] :=
  branchCutsAreThin_cons (branchCutsAreThin_of_moves h1) <| branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨hb, hn, hq⟩ := h2 env hcs
    have hF := hF.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_complex F _).1 h
    have h4 := hF.mono fun v h => And.intro (h3 _ h.1).1 (And.intro (h3 _ h.1).2.1
      (And.intro (h.2 (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (List.mem_singleton_self _)).2 (h3 _ h.1).2.2))
    simp [evalWithPowers, -eventually_and] at h4
    refine ⟨h4.mono fun v w => ?_, (hasNonzeroDerivativeNear_power_add_ln (a := env "a") hb hn hq h4).congr fun v => ?_⟩
    · simp [DefinedWithPowers, evalWithPowers]
      exact ⟨w.1, ⟨w.2.1, Complex.slitPlane_ne_zero w.2.2.1⟩, w.2.2.2⟩
    · simp [evalWithPowers]
      rfl

/-- RUBI 3.5 #14, off the branch cuts. -/
theorem rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_complex : rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.HoldsForAllExponentsWithHeads rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads])
    (fun E _ => Section03_05.branchCutsAreThin_power_add_ln (by decide) (fun env hcs => by
      simp [rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
      tauto) fun env hF => by
      simp [rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, DefinedWithPowers, evalWithPowers] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (-1)) → (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.1.1.1 w.1.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (complexAwayFromLogCut E).ln (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) ((a * (powerAwayFromLogCut E).pow t m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (powerAwayFromLogCut E).pow t (m + -1) = (powerAwayFromLogCut E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine ((E1.mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul (a * m * (b * n * q)⁻¹)).fun_neg).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring

/-- RUBI 3.5 #14, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm_holds_real : rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (-1)) → (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.1.1.1 w.1.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) ((a * (PowerExtension.realWithHeads E).pow t m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExtension.realWithHeads E).pow t (m + -1) = (PowerExtension.realWithHeads E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine ((E1.mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul (a * m * (b * n * q)⁻¹)).fun_neg).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring⟩

/-- RUBI 3.5 #17, off the branch cuts. -/
theorem rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm_holds_complex : rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm.HoldsForAllExponentsWithHeads rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm.heads])
    (fun E _ => Section03_05.branchCutsAreThin_power_add_ln (by decide) (fun env hcs => by
      simp [rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
      tauto) fun env hF => by
      simp [rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm, DefinedWithPowers, evalWithPowers] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (-1)) → (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (complexAwayFromLogCut E).ln (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) ((a * (powerAwayFromLogCut E).pow t m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (powerAwayFromLogCut E).pow t (m + -1) = (powerAwayFromLogCut E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩
    refine ((E1.const_mul e).mul_const (b * n * q)⁻¹).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp

/-- RUBI 3.5 #17, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm_holds_real : rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedFormRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (-1)) → (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) ((a * (PowerExtension.realWithHeads E).pow t m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExtension.realWithHeads E).pow t (m + -1) = (PowerExtension.realWithHeads E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩
    refine ((E1.const_mul e).mul_const (b * n * q)⁻¹).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp⟩

/-- RUBI 3.5 #18, off the branch cuts. -/
theorem rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_off_all_cuts : rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.HoldsOffAllCutsWithHeads rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads])
    (fun E _ => Section03_05.branchCutsAreThin_power_add_ln (by decide) (fun env hcs => by
      simp [rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
      tauto) fun env hF => by
      simp [rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, DefinedWithPowers, evalWithPowers] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r, env "u" = u at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (-1)) → (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (complexAwayFromLogCut E).ln (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) ((a * (powerAwayFromLogCut E).pow t m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (powerAwayFromLogCut E).pow t (m + -1) = (powerAwayFromLogCut E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add hΦ).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp
    ring

theorem rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_complex : rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.HoldsForAllExponentsWithHeads rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads .complex := .of_off_all_cuts (by decide) rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_off_all_cuts

/-- RUBI 3.5 #18, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm_holds_real : rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r, env "u" = u at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (-1)) → (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) ((a * (PowerExtension.realWithHeads E).pow t m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExtension.realWithHeads E).pow t (m + -1) = (PowerExtension.realWithHeads E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add hΦ).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp
    ring⟩

/-- RUBI 3.5 #19, off the branch cuts. -/
theorem rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_complex : rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.HoldsForAllExponentsWithHeads rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads])
    (fun E _ => Section03_05.branchCutsAreThin_power_add_ln (by decide) (fun env hcs => by
      simp [rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
      tauto) fun env hF => by
      simp [rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, DefinedWithPowers, evalWithPowers] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (-1)) → (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (complexAwayFromLogCut E).ln (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) ((a * (powerAwayFromLogCut E).pow t m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (powerAwayFromLogCut E).pow t (m + -1) = (powerAwayFromLogCut E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul ((b * d * n * q + -(a * e * m)) * (b * n * q)⁻¹))).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring

/-- RUBI 3.5 #19, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm_holds_real : rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (-1)) → (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) ((a * (PowerExtension.realWithHeads E).pow t m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow t n)) q)⁻¹ * _) t :=
      hasDerivAt_fun_comp (f := fun v => (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExtension.realWithHeads E).pow t (m + -1) = (PowerExtension.realWithHeads E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul ((b * d * n * q + -(a * e * m)) * (b * n * q)⁻¹))).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring⟩

/-- RUBI 3.5 #22, over ℝ. -/
theorem rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm_holds_real : rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm.HoldsForAllExponentsWithHeads rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "q" = q at *
    obtain ⟨h1, h2, a0, n0⟩ := hcs
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) ^ 2) (-1)) → (a * (PowerExtension.realWithHeads E).pow v m + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => pow_ne_zero_iff two_ne_zero |>.1 (right_ne_zero_of_mul (K.ne_zero _ _ h))
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have l0 := K.ne_zero _ _ w.1.2.2
    have w0 := W0 t w.2.2
    have D := (Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.1.1.1 w.1.2.1.1 w.1.2.1.2 w.1.2.2).const_mul (a * n)
    rw [K.pow_sub_one _ l0] at D
    refine ⟨hF.mono fun v w => ⟨w.1.2.1, w.2.1, ?_⟩, ?_⟩
    · exact .inl ⟨⟨a0, n0⟩, W0 v w.2.2⟩
    refine (((Section03_05.deriv_ln_power K L w.1.2.1.1 w.1.2.1.2).const_mul d).fun_mul
      (D.fun_inv (mul_ne_zero (mul_ne_zero a0 n0) w0))).congr_deriv ?_
    have he : e = -(d * m) * n⁻¹ := by field_simp; linear_combination h1
    have hf : f = -(b * d * (q + -1)) * a⁻¹ := by field_simp; linear_combination h2
    rw [he, hf]
    field_simp
    ring⟩

/-- RUBI 3.5 #22, off the branch cut. -/
theorem rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm_holds_complex : rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm.HoldsForAllExponentsWithHeads rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "q" = q at *
    obtain ⟨h1, h2, a0, n0⟩ := hcs
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) ^ 2) (-1)) → (a * (powerAwayFromLogCut E).pow v m + b * (powerAwayFromLogCut E).pow ((complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => pow_ne_zero_iff two_ne_zero |>.1 (right_ne_zero_of_mul (K.ne_zero _ _ h))
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have l0 := K.ne_zero _ _ w.1.2.2
    have w0 := W0 t w.2.2
    have D := (Section03_05.deriv_power_add_ln (a := a) (b := b) K L w.1.1.1 w.1.2.1.1 w.1.2.1.2 w.1.2.2).const_mul (a * n)
    rw [K.pow_sub_one _ l0] at D
    refine ⟨hF.mono fun v w => ⟨w.1.2.1, w.2.1, ?_⟩, ?_⟩
    · exact .inl ⟨⟨a0, n0⟩, W0 v w.2.2⟩
    refine (((Section03_05.deriv_ln_power K L w.1.2.1.1 w.1.2.1.2).const_mul d).fun_mul
      (D.fun_inv (mul_ne_zero (mul_ne_zero a0 n0) w0))).congr_deriv ?_
    have he : e = -(d * m) * n⁻¹ := by field_simp; linear_combination h1
    have hf : f = -(b * d * (q + -1)) * a⁻¹ := by field_simp; linear_combination h2
    rw [he, hf]
    field_simp
    ring

/-- RUBI 3.5 #2, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm_holds_real : rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedFormRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1.1
    have l0 := K.ne_zero _ _ w.1.1.2
    have D1 := Section03_05.deriv_ln_power K L w.1.1.1.1 w.1.1.1.2
    have D2 := hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul c (log_deriv_pow K
      (D1.congr_deriv (mul_inv_cancel_left₀ l0 _).symm) w.1.1.2)) w.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨w.1.1.1, w.1⟩, .inl hcs⟩, ne_zero_of_or K w.2⟩, ?_⟩
    refine (((D1.fun_mul ((D2.const_mul b).const_add a)).mul_const n⁻¹).fun_add ((Real.hasDerivAt_log t0).const_mul (b * p)).fun_neg).congr_deriv ?_
    field_simp
    ring⟩

/-- RUBI 3.5 #2, off the branch cuts. -/
theorem rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm_holds_complex : rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm.HoldsForAllExponentsWithHeads rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm.heads])
    (fun E _ => branchCutsAreThin_cons (branchCutsAreThin_ln_pow (by decide) (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm] using HasNonzeroDerivativeNear.var t⟩)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1.1
    have l0 := K.ne_zero _ _ w.1.1.2
    obtain ⟨-, -, n0, p0⟩ := hcs
    have D1 := Section03_05.deriv_ln_power K L w.1.1.1.1 w.1.1.1.2
    have D2 := hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul c (log_deriv_pow K
      (D1.congr_deriv (mul_inv_cancel_left₀ l0 _).symm) w.1.1.2)) w.1.2
    refine ⟨by filter_upwards [hF, hD] with v w z; exact ⟨⟨⟨w.1.1.1, w.1⟩, .inl n0⟩, z.1⟩, ?_⟩
    refine (((D1.fun_mul ((D2.const_mul b).const_add a)).mul_const n⁻¹).fun_add ((L.ln _ hD.self_of_nhds.1).const_mul (b * p)).fun_neg).congr_deriv ?_
    field_simp
    ring

end OSR.Rubi
