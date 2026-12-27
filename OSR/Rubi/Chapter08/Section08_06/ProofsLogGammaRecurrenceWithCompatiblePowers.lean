module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.StatedRules001To025
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_06.ProofsRules007To025
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # A log-gamma recurrence on the real power domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

def logGammaIntegralShift : Condition := .or (.nint (.var "m")) (.int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))

def logGammaNoNegativePowerBase : List Condition := [
  .or logGammaIntegralShift (.or (.ge (.var "e") (.int 0)) (.ge (.int 0) (.var "c"))),
  .or logGammaIntegralShift (.or (.ge (.int 0) (.var "e")) (.or (.nint (.var "n"))
    (.ge (.int 0) (.app2 .mul (.var "c") (.pow (.int (-1)) (.var "n"))))))]

/-- The real powers must have a value; the excluded log-gamma argument must not be identically zero. -/
def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers : CalculusRule := { rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction with
  id := "integration.rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers"
  legacyId := some "rubi:8 Special functions/8.6 Gamma functions:20"
  conditions := [.ne (.var "m") (.int (-1)), .ne (.var "d") (.int 0),
    .or (.ne (.var "b") (.int 0)) (.ne (.var "a") (.int 0)),
    .or (.ne (.var "n") (.int 0))
      (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "c")))) (.int 0)),
    ] ++ logGammaNoNegativePowerBase
  offCutComplex := [] }

noncomputable def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers.heads : List HeadSemantics := rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads

private theorem hasDerivAt_log_gamma_recurrence [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    (L : LogDerivativeLaws I) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (he : ∀ u w, I.lnDefined u → P.powDefined u w ∧ P.pow u w = I.exp (I.ln u * w))
    {env : String → 𝕜} {t : 𝕜} (hcs : ∀ c ∈ rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.body)
    (hz : ∀ᶠ x in 𝓝 t,
      env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) ≠ 0)
    (hq : ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "b" * env "d" * env "n") ∧
      P.powDefined (env "e" * x) (-(env "b" * env "d" * env "n")) ∧
      P.powDefined (env "e" * x) (env "m" + -(env "b" * env "d" * env "n"))) :
    (∀ i ∈ rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.integrals, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.integrals,
          HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env "x" t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v)
            rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.result) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v)
              rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.result) (evalWithPowers I P (Function.update env "x" t) rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.body) t := by
  simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "p" = p, env "d" = d, env "a" = a, env "b" = b, env "c" =
      c, env "n" = n at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have he0 := left_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hc := left_ne_zero_of_mul (L.ln_ne _ hl.self_of_nhds)
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * P.pow x n) (b * d) := hl.mono fun x h => (he _ _ h).1
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  have h4 := hq.mono fun _ h => h.1
  have hneg := hq.mono fun _ h => h.2.1
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hxe : HasDerivAt (fun v => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  have D1 := K.hasDerivAt_comp_div (f := fun v => e * v) h3.self_of_nhds hxe
  have D2 := K.hasDerivAt_comp_div (f := fun v => e * v) h4.self_of_nhds hxe
  have D3 := K.hasDerivAt_comp_div (f := fun v => c * P.pow v n) h2.self_of_nhds
    ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul c)
  have hT := A.ne_zero _ _ hn.self_of_nhds
  have hq0 : P.pow (e * t) (b * d * n) ≠ 0 := A.ne_zero _ _ h4.self_of_nhds
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := d) hn.self_of_nhds hl.self_of_nhds
  have hP1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  have hQ := A.ne_zero _ _ h2.self_of_nhds
  have hP2 := (A.add _ m (-(b * d * n)) hp.self_of_nhds hneg.self_of_nhds).2
  have hD : ∀ᶠ x in 𝓝 t, d * (a + b * I.ln (c * P.pow x n)) ∈ DG p := ‹_›
  have h5 := hq.mono fun _ h => h.2.2
  have h6 : ∀ᶠ x in 𝓝 t, P.powDefined (d * (a + b * I.ln (c * P.pow x n))) (p + -1) :=
    hD.mp (hz.mono fun x h0 h => (gp.deriv _ _ h h0).1)
  have h7 : ∀ᶠ x in 𝓝 t, ¬m + 1 = 0 ∧ ¬P.pow (c * P.pow x n) (b * d) = 0 ∨
      P.powDefined ((m + 1) * P.pow (c * P.pow x n) (b * d)) (-1) :=
    h2.mono fun x h => .inl ⟨hm, A.ne_zero _ _ h⟩
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have D4 := (gp.deriv _ _ hD.self_of_nhds (K.ne_zero _ _ h6.self_of_nhds)).2.comp t hu
  have hX : I.exp (-(d * (a + b * I.ln (c * P.pow t n)))) =
      I.exp (-(a * d)) * (P.pow (c * P.pow t n) (b * d))⁻¹ := by
    rw [(he _ _ hl.self_of_nhds).2, ← C.exp_neg, ← C.exp_add]
    congr 1
    ring
  have hP3 := (A.add _ (b * d * n) (-(b * d * n)) h4.self_of_nhds hneg.self_of_nhds).2
  rw [add_neg_cancel, show P.pow (e * t) 0 = 1 by simpa using K.pow_int (e * t) 0] at hP3
  have hP4 : P.pow (e * t) (-(b * d * n)) = (P.pow (e * t) (b * d * n))⁻¹ :=
    eq_inv_of_mul_eq_one_right hP3.symm
  refine (((D1.fun_mul D4).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (((D2.const_mul (b * d * n * I.exp (-(a * d)))).fun_mul ((D3.fun_inv hQ).mul_const
      (m + 1)⁻¹)).fun_mul H1)).congr_deriv ?_
  have hq1 := hq0
  simp only [Function.comp]
  rw [hX, hP1, hP2, hP4]
  generalize P.pow (c * P.pow t n) (b * d) = v1 at *
  generalize P.pow (e * t) (b * d * n) = v2 at *
  generalize P.pow (d * (a + b * I.ln (c * P.pow t n))) (p + -1) = v3
  generalize Γ₂ _ _ = v4
  field_simp
  ring

private theorem compatible_log_gamma_isolated [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    ExcludedPointsAreIsolatedForAllExponents I P "x"
      rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers.conditions
      rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.body
      rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.excluded := by
  intro env hcs t hF p hp
  obtain rfl := List.mem_singleton.1 hp
  simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  obtain ⟨-, hd, hb, hn, -⟩ := hcs
  simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, I.toInt?_eq] at hF ⊢
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := hF
  refine ⟨⟨h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds⟩, hd, ?_⟩
  by_cases hb0 : env "b" = 0
  · exact Filter.Eventually.of_forall fun _ => by simpa [hb0] using hb.resolve_left (not_not_intro hb0)
  by_cases hn0 : env "n" = 0
  · have hC := (hn.resolve_left (not_not_intro hn0)).2
    exact Filter.Eventually.of_forall fun v => by
      simpa [hn0, show P.pow v 0 = 1 by simpa using K.pow_int v 0] using hC
  exact eventually_ne_zero_log K L (a := env "a") hb0 hn0 h1.self_of_nhds h2.self_of_nhds

private theorem positive_weight_base (E : HeadInterpretation ℝ) {e c n x : ℝ}
    (he : e ≠ 0) (hx : x ≠ 0) (hn : (PowerExtension.realWithHeads E).powDefined x n)
    (hl : 0 < c * (PowerExtension.realWithHeads E).pow x n)
    (hpos : 0 ≤ e ∨ c ≤ 0)
    (hneg : e ≤ 0 ∨ (∀ k : ℤ, n ≠ k) ∨ c * (-1 : ℝ) ^ n ≤ 0) : 0 < e * x := by
  by_cases hxpos : 0 < x
  · have hc := pos_of_mul_pos_left hl (Real.rpow_pos_of_pos hxpos n).le
    exact mul_pos (lt_of_le_of_ne (hpos.resolve_right hc.not_ge) (Ne.symm he)) hxpos
  have hxneg := lt_of_le_of_ne (le_of_not_gt hxpos) hx
  change 0 < x ∨ (x ≠ 0 ∧ ∃ k : ℤ, n = k) at hn
  obtain ⟨_, k, rfl⟩ := hn.resolve_left hxpos
  change 0 < c * x ^ (k : ℝ) at hl
  rw [Real.rpow_intCast, show x = (-1) * (-x) by ring, mul_zpow] at hl
  have hc : 0 < c * (-1 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_intCast]
    rw [← mul_assoc] at hl
    exact pos_of_mul_pos_left hl (zpow_pos (neg_pos.mpr hxneg) _).le
  have he0 := hneg.resolve_right (fun h => h.elim (fun h => h k rfl) hc.not_ge)
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne he0 he) hxneg

theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers.heads
    rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers.heads, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads, Heads.incompleteGamma],
      fun E hE => ⟨compatible_log_gamma_isolated (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E), reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩⟩
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have hf : ∀ᶠ v in 𝓝 t, P.powDefined (env "e" * v) (env "m") :=
    rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined (hF.mono fun _ h => h.1)
  have hlog : ∀ᶠ v in 𝓝 t, P.powDefined v (env "n") ∧ 0 < env "c" * P.pow v (env "n") := by
    filter_upwards [hF] with v hv
    have h := hv.1
    change DefinedWithPowers _ _ (Function.update env "x" v)
      rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.body at h
    simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
    exact h.2.1
  have hpos := hcs (logGammaNoNegativePowerBase[0]'(by decide))
    (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers,
      logGammaNoNegativePowerBase])
  have hneg := hcs (logGammaNoNegativePowerBase[1]'(by decide))
    (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers,
      logGammaNoNegativePowerBase])
  simp only [logGammaNoNegativePowerBase, List.getElem_cons_zero, List.getElem_cons_succ,
    ConditionHoldsWithPowers] at hpos hneg
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (env "e" * v) (env "b" * env "d" * env "n") ∧
      P.powDefined (env "e" * v) (-(env "b" * env "d" * env "n")) ∧
      P.powDefined (env "e" * v) (env "m" + -(env "b" * env "d" * env "n")) := by
    filter_upwards [hf, hlog] with v hv ⟨hn, hl⟩
    have h0 := K.ne_zero _ _ hv
    by_cases hq : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) P env logGammaIntegralShift
    · simp [logGammaIntegralShift, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.toInt?_eq] at hq
      rcases hq with hm | ⟨k, hk⟩
      · have h := fun q => (InverseAndHalfIntegerPowerLaws.real E).any _ _ q hm hv
        exact ⟨h _, h _, h _⟩
      · have hn := K.int_defined _ (-k) h0
        refine ⟨hk.symm ▸ K.int_defined _ k h0, ?_, ?_⟩
        · simpa [hk] using hn
        · exact K.defined_of_eq_add_int (-k) hv (by simp [hk])
    · have hpp : 0 ≤ env "e" ∨ env "c" ≤ 0 := by
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, le_iff_lt_or_eq, eq_comm] using hpos.resolve_left hq
      have hnn : env "e" ≤ 0 ∨ (∀ k : ℤ, env "n" ≠ k) ∨ env "c" * (-1 : ℝ) ^ env "n" ≤ 0 := by
        have H := hneg.resolve_left hq
        simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at H
        rcases H with (h | h) | h | ⟨_, h | h | h⟩
        · exact .inl (le_of_lt h)
        · exact .inl (le_of_eq h.symm)
        · exact .inr (.inl h)
        · exact .inr (.inr (le_of_lt h))
        · exact .inr (.inr (by rw [h, zero_mul]))
        · change (-1 : ℝ) ^ env "n" = 0 at h
          exact .inr (.inr (by rw [h, mul_zero]))
      have H := positive_weight_base E (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0) hn hl hpp hnn
      exact ⟨Or.inl H, Or.inl H, Or.inl H⟩
  exact hasDerivAt_log_gamma_recurrence K (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
    (LogDerivativeLaws.real_with_heads E)
    (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionWithCompatiblePowers.heads, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads])))
    (Section08_06.IncompleteGammaPowerLaws.real E) (fun u w (h : 0 < u) => ⟨.inl h, Real.rpow_def_of_pos h w⟩)
    hcs (hF.mono fun _ h => h.1)
    (rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_eventually_d_mul_linear_in_log_ne_zero hF)
    hp

end OSR.Rubi
