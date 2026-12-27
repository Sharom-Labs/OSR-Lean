module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_06.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPoints
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
incomplete gamma function (`IncompleteGammaDerivativeLaws`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

variable {Γ : 𝕜 → 𝕜 → 𝕜} {Dₐ : 𝕜 → Set 𝕜}

theorem rubi08_06Rule004IncompleteGammaOverXReduction_holds_of_laws (K : PowerDerivativeLaws I P) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ Dₐ) :
    ReductionHoldsForAllExponents I P "x" rubi08_06Rule004IncompleteGammaOverXReduction.conditions rubi08_06Rule004IncompleteGammaOverXReduction.body
      rubi08_06Rule004IncompleteGammaOverXReduction.result rubi08_06Rule004IncompleteGammaOverXReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_06Rule004IncompleteGammaOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "b" = b at *
  obtain ⟨hD, hx⟩ := hF
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hx.self_of_nhds
  have hD1 := gc.sub_one n hcs.1 hcs.2.1
  refine ⟨by simp [hD1, hx], fun Φ hΦ => ⟨by simp [hD1], ?_⟩⟩
  obtain ⟨g', hg, hs⟩ := gc.step _ _ (hD1 (b * t))
  have H := (hg.comp t ((hasDerivAt_id' t).const_mul b)).fun_neg.fun_add (hΦ.const_mul (n + -1))
  refine H.congr_deriv ?_
  rw [neg_add_cancel_right] at hs
  rw [hs]
  field_simp
  ring

theorem rubi08_06Rule004IncompleteGammaOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule004IncompleteGammaOverXReduction.heads rubi08_06Rule004IncompleteGammaOverXReduction .real :=
  ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_real, fun E hE => rubi08_06Rule004IncompleteGammaOverXReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_06.IncompleteGammaDerivativeLaws.real hE)⟩

theorem rubi08_06Rule004IncompleteGammaOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule004IncompleteGammaOverXReduction.heads rubi08_06Rule004IncompleteGammaOverXReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_complex, fun E hE => rubi08_06Rule004IncompleteGammaOverXReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_06.IncompleteGammaDerivativeLaws.complex hE)⟩

theorem rubi08_06Rule005IncompleteGammaOverXReduction_holds_of_laws (K : PowerDerivativeLaws I P) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ Dₐ) (oc : ∀ a b, I.lt a b → a ≠ b) :
    ReductionHoldsForAllExponents I P "x" rubi08_06Rule005IncompleteGammaOverXReduction.conditions rubi08_06Rule005IncompleteGammaOverXReduction.body
      rubi08_06Rule005IncompleteGammaOverXReduction.result rubi08_06Rule005IncompleteGammaOverXReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_06Rule005IncompleteGammaOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "b" = b at *
  obtain ⟨hD, hx⟩ := hF
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hx.self_of_nhds
  have hn : n ≠ 0 := oc _ _ hcs.2.1
  have hD1 : ∀ᶠ v in 𝓝 t, b * v ∈ Dₐ (n + 1) := hD.mono fun v => gc.add_one n _
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  obtain ⟨g', hg, hs⟩ := gc.step _ _ hD.self_of_nhds
  have H := ((hg.comp t ((hasDerivAt_id' t).const_mul b)).mul_const n⁻¹).fun_add
    (hΦ.const_mul n⁻¹)
  refine H.congr_deriv ?_
  rw [hs]
  field_simp
  ring

theorem rubi08_06Rule005IncompleteGammaOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule005IncompleteGammaOverXReduction.heads rubi08_06Rule005IncompleteGammaOverXReduction .real :=
  ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_real, fun E hE => rubi08_06Rule005IncompleteGammaOverXReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_06.IncompleteGammaDerivativeLaws.real hE)
    StrictOrderLaws.real.ne⟩

theorem rubi08_06Rule005IncompleteGammaOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule005IncompleteGammaOverXReduction.heads rubi08_06Rule005IncompleteGammaOverXReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_complex, fun E hE => rubi08_06Rule005IncompleteGammaOverXReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_06.IncompleteGammaDerivativeLaws.complex hE)
    StrictOrderLaws.complex.ne⟩

theorem rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated.heads rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated.heads, Heads.incompleteGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated.heads rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated.heads, Heads.incompleteGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩


/-- By parts, with `x` as the integral of `1`. -/
theorem rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (Lc : LogDerivativeLaws I)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ Dₐ)
    (hg : ∀ p, ∀ z ∈ Dₐ p, z ≠ 0 → P.powDefined z (p + -1) ∧
      HasDerivAt (Γ p) (-(P.pow z (p + -1) * I.exp (-z))) z)
    (he : ∀ u w, I.lnDefined u → P.powDefined u w ∧ P.pow u w = I.exp (I.ln u * w)) :
    rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
    obtain ⟨hd, hb, hc, hn⟩ := hcs
    obtain ⟨⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hd, hb, hc, hn⟩ := hcs
  obtain ⟨⟨⟨hp, hl⟩, hD⟩, -, hr⟩ := hF
  have h1 : ∀ᶠ v in 𝓝 t, P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (p + -1) :=
    (hD.and hr).mono fun v h => (hg _ _ h.1 (mul_ne_zero hd h.2)).1
  have h2 : ∀ᶠ v in 𝓝 t, P.powDefined (c * P.pow v n) (b * d) := hl.mono fun v h => (he _ _ h).1
  have h3 : ∀ᶠ v in 𝓝 t, P.pow (c * P.pow v n) (b * d) ≠ 0 := hl.mono fun v h => by
    rw [(he _ _ h).2]; exact A.exp_ne _
  have h4 : ∀ᶠ v in 𝓝 t, ¬P.pow (c * P.pow v n) (b * d) = 0 ∨
      P.powDefined (P.pow (c * P.pow v n) (b * d)) (-1) := h3.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hz := hasDerivAt_linear_ln_monomial K Lc (a := a) (b := b) (d := d) hp.self_of_nhds hl.self_of_nhds
  have hG := (hg _ _ hD.self_of_nhds (mul_ne_zero hd hr.self_of_nhds)).2.comp t hz
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add (hΦ.const_mul (b * d * n * I.exp (-(a * d))))
  refine H.congr_deriv ?_
  have h5 : I.exp (-(d * (a + b * I.ln (c * P.pow t n)))) =
      I.exp (-(a * d)) * (P.pow (c * P.pow t n) (b * d))⁻¹ := by
    rw [(he _ _ hl.self_of_nhds).2, ← A.exp_neg, ← A.exp_add]
    congr 1
    ring
  have h6 := h3.self_of_nhds
  simp only [Function.comp, h5]
  field_simp
  ring

theorem rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction.heads rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_real, fun E hE => rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (Section08_06.IncompleteGammaDerivativeLaws.real hE)
    (fun p z hz h0 => by
      refine ⟨?_, sub_eq_add_neg p 1 ▸ hasDerivAt_realIncompleteGamma hz⟩
      rcases hz with hz | ⟨n, rfl⟩
      · exact Or.inl hz
      · exact Or.inr ⟨h0, n, by push_cast; ring⟩)
    fun u w hu => ⟨Or.inl hu, Real.rpow_def_of_pos hu w⟩⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction` over ℂ, off the branch cut and the excluded points. -/
theorem rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction.heads rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) Section08_06.incompleteGamma_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction]) (by simp [rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_06.IncompleteGammaDerivativeLaws.complex hE
      rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).fn (LogDerivativeLaws.complex_away_from_log_cut E)
        ⟨H.head, H.dom, H.add_one, H.sub_one, H.step⟩
        (fun p z hz h0 => by
          refine ⟨?_, sub_eq_add_neg p 1 ▸ hasDerivAt_complexIncompleteGamma hz⟩
          rcases hz with hz | ⟨n, rfl⟩
          · exact Or.inl hz
          · exact Or.inr ⟨h0, n, by push_cast; ring⟩)
        fun u w hu => ⟨Or.inl hu, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu) w⟩

end

end OSR.Rubi
