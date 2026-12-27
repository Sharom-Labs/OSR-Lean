module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Rubi.Chapter03.Section03_04.StatedRules017To033
public import OSR.Toolkit.ReciprocalExponent
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmLinear
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.LogarithmRatios

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: integration by parts, factors in another order, and the substitution `y = x ^ n` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.4 #17: the same function, with its factors in another order. -/
theorem rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.conditions rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.body rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.result rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.integrals := by
  intro env _ t hF
  simp only [rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_real : rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .real := rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws _ _

theorem rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_complex : rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws _ _

/-- RUBI 3.4 #23: the same function, with its factors in another order. -/
theorem rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.conditions rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.body rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.result rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.integrals := by
  intro env _ t hF
  simp only [rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_real : rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .real := rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws _ _

theorem rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_complex : rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws _ _

/-- RUBI 3.4 #24 with the exponent `(m + 1)/n - 1`: the substitution `y = x ^ n`. -/
theorem rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (R : ReciprocalPower P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected.conditions rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected.body rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected.result
      rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected.integrals rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => K.env_ne_zero_of_int_div_condition (hc _ (.head _)))
    fun env hc hn v hv =>
      have hz := reciprocal_int K (hc _ (.head _))
      .mul_right (.mul_right (EqualValuesUpToFactor.power_reciprocal K A R hv hz hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (EqualValues.power_reciprocal K R hv hz hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
          (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl)
            (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected_holds_real : rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected.HoldsForAllExponents .real :=
  rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real ReciprocalPower.real

theorem rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected_holds_complex : rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule033XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionCorrected_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex ReciprocalPower.complex

/-- `a + b ln (c (d + e x ^ n) ^ p)`. -/
theorem Section03_04.deriv_ln_binomial {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) (a b : 𝕜) {c d e n p t : 𝕜} (hx : P.powDefined t n) (hu : P.powDefined (d + e * P.pow t n) p)
    (hl : I.lnDefined (c * P.pow (d + e * P.pow t n) p)) :
    HasDerivAt (fun x => a + b * I.ln (c * P.pow (d + e * P.pow x n) p))
      (b * e * n * p * (P.pow t (n + -1) * (d + e * P.pow t n)⁻¹)) t := by
  have h0 := K.ne_zero _ _ hu
  have h1 : HasDerivAt (fun x => d + e * P.pow x n)
      ((d + e * P.pow t n) * (e * (n * P.pow t (n - 1)) * (d + e * P.pow t n)⁻¹)) t :=
    (((K.deriv _ _ hx).const_mul e).const_add d).congr_deriv (by field_simp)
  refine (((hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul c (log_deriv_pow K h1 hu)) hl).const_mul b).const_add
    a).congr_deriv ?_
  rw [← sub_eq_add_neg]
  ring

/-- RUBI 3.4 #13, off the branch cuts. -/
theorem rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReduction_holds_complex : rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined v n → (powerAwayFromLogCut E).powDefined v (n + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hg := hcs.2.2.2
    have hy := ne_zero_of_or K h.1.2
    refine ⟨hF.mono fun v w => ⟨⟨shift _ w.1.1.1.1, w.2.1⟩, w.1.1.1.1, .inl (K.ne_zero _ _ w.1.1.1.2)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1⟩, .inl hg⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hg hy (L.ln _ h.2.1) (log_deriv_linear hy)
      (Section03_04.deriv_ln_binomial K L a b h.1.1.1.1 h.1.1.1.2 h.1.1.2) (hΦ.congr_deriv (by ring))

/-- RUBI 3.4 #13, with `ln |·|` over ℝ. -/
theorem rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm_holds_real : rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined v n → (PowerExtension.realWithHeads E).powDefined v (n + -1) :=
      fun v hv => by simpa using K.shift_defined _ _ (-1) hv
    have hy := ne_zero_of_or K h.2
    refine ⟨hF.mono fun v w => ⟨⟨shift _ w.1.1.1, ne_zero_of_or K w.2⟩, w.1.1.1, .inl (K.ne_zero _ _ w.1.1.2)⟩,
      fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1⟩, .inl hcs⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hcs hy (Real.hasDerivAt_log hy) (log_deriv_linear hy)
      (Section03_04.deriv_ln_binomial K L a b h.1.1.1 h.1.1.2 h.1.2) (hΦ.congr_deriv (by ring))⟩

end OSR.Rubi
