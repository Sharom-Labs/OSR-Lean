module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules046To058
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Liₖ(e x^q)` and a power of `a + b ln(c x^n)`.  Over ℂ the integrand is also defined
where the argument of the logarithm is on its branch cut; the proofs over ℂ leave those points out.
-/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.1.5 #32, in any interpretation with these laws. -/
theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I) (pl :
    PolyLogDerivativeLaws I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.conditions rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.body rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.result rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" =
      c, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : m ≠ 0 := ‹_›
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x m := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, -(d * f * P.pow x m) ∈ DLis :=
    ‹∀ᶠ x in 𝓝 t, I.lnDefined (d * (e + f * P.pow x m))›.mono fun x h => by
      have := hlD _ h
      rwa [show 1 - d * (e + f * P.pow x m) = -(d * f * P.pow x m) by
        linear_combination -‹d * e = 1›] at this
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) p := ‹_›
  have hp' := eventually_pow_defined_of_int_shift K (-1) hp (p := p + -1) (by push_cast; rfl)
  have ht := K.ne_zero _ _ hx.self_of_nhds
  have hU := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have H2 := K.hasDerivAt_comp (f := fun v => a + b * I.ln (c * P.pow v n)) hp.self_of_nhds hu
  have hL := pl.hasDerivAt_pow (e := -(d * f)) (s := 1) K hx.self_of_nhds
    (by simpa using hD.self_of_nhds) (A.ne_zero _ _ hx.self_of_nhds)
  simp only [neg_mul] at hL
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, show 1 - -(d * f * P.pow t m) =
    d * (e + f * P.pow t m) by linear_combination -‹d * e = 1›] at hL
  refine ((((hL.fun_mul H2).mul_const m⁻¹).fun_neg).fun_add
    (H1.const_mul (b * n * p * m⁻¹))).congr_deriv ?_
  rw [sub_eq_add_neg p 1]
  field_simp
  ring

/-- RUBI 3.1.5 #32, over ℝ. -/
theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads, Heads.polyLog],
    fun E hE => rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 3.1.5 #36, in any interpretation with these laws. -/
theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I) (pl :
    PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.conditions rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.body rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.result rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    I.toInt?_eq] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" =
      n at *
  casesm* _ ∧ _
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined x q := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, e * P.pow x q ∈ DLis := ‹_›
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have hL := pl.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  have H3 := (hasDerivAt_id' t).fun_mul hL
  refine (((((((hasDerivAt_id' t).const_mul (b * n)).fun_mul hL).fun_neg).fun_add
    (H3.fun_mul hu)).fun_add (H1.const_mul (b * n * q))).fun_add
      ((H2.const_mul q).fun_neg)).congr_deriv ?_
  field_simp
  ring

/-- RUBI 3.1.5 #36, over ℝ. -/
theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, Heads.polyLog],
    fun E hE => rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))⟩

/-- RUBI 3.1.5 #40 with the added condition, in any interpretation with these laws. -/
theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws
    I) (pl : PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.body
        rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    pl.head, pl.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" =
      b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined x q := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, e * P.pow x q ∈ DLis := ‹_›
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have hL := pl.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hp' : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hdt : HasDerivAt (fun v => d * v) d t := by simpa using (hasDerivAt_id' t).const_mul d
  have D1 := K.hasDerivAt_comp_div (f := fun v => d * v) hp'.self_of_nhds hdt
  have hP1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  refine (((((((D1.const_mul (b * n)).fun_mul hL).mul_const (((m + 1) ^ 2)⁻¹ *
      d⁻¹)).fun_neg).fun_add
    (((D1.fun_mul hL).fun_mul hu).mul_const ((m + 1)⁻¹ * d⁻¹))).fun_add
      (H1.const_mul (b * n * q * ((m + 1) ^ 2)⁻¹))).fun_add
        ((H2.const_mul (q * (m + 1)⁻¹)).fun_neg)).congr_deriv ?_
  rw [hP1]
  field_simp
  ring

/-- RUBI 3.1.5 #40 with the added condition, over ℝ. -/
theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads
    rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, Heads.polyLog],
    fun E hE => rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
        (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))⟩

/-- RUBI 3.1.5 #40 with the added condition, over ℂ off the branch cut of `ln(c x^n)`. -/
theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads
    rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, Heads.polyLog])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E hE => rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg
      (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction` over ℂ, off the branch cuts. -/
theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      have hd := ne_zero_of_conditionHoldsWithPowers hcs "d" (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction])
      have hf := ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction])
      have hm := ne_zero_of_conditionHoldsWithPowers hcs "m" (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction])
      have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction])
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction])
      rcases List.mem_pair.1 he with rfl | rfl
      · exact ((((((HasNonzeroDerivativeNear.var t).pow hm (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "m")
          (.var "x") (by decide) (hF _ (by decide))))).const_mul
          hf).const_add (env "e")).const_mul hd).congr fun v => by simp [evalWithPowers,
              PowerExtension.complexWithHeads])
      · exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hc hn (hF _ (by decide)))
    fun E hE => rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads]))) one_sub_mem_polyLogPlane

/-- `rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction]) (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))

end

end OSR.Rubi
