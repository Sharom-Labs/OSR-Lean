module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_08.Lemmas
import OSR.Toolkit.BranchCutPoints
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Li₂(z)' = -ln(1 - z)/z`; the rules leave out the point where `a + b x = 0`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 8.8 #11, in any interpretation with these laws. -/
theorem rubi08_08Rule012PolylogOfLinearOverLinearReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis) (hone : ∀
    z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rubi08_08Rule012PolylogOfLinearOverLinearReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_08Rule012PolylogOfLinearOverLinearReduction])
    simpa [rubi08_08Rule012PolylogOfLinearOverLinearReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule012PolylogOfLinearOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((hasDerivAt_const_add_const_mul (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have he : e ≠ 0 := ‹_›
  have h4 := K.ne_zero_of_ne_zero_or_powDefined_neg_one 
    (‹∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1)›).self_of_nhds
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H2 := (hone _ hD.self_of_nhds).2
  have e2 : e * (1 - c * (a + b * t)) = -(b * c) * (d + e * t) := by
    linear_combination ‹c * (b * d + -(a * e)) + e = 0›
  have h5 : 1 - c * (a + b * t) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at e2
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hb hc)) h4 e2.symm
  have e3 : (d + e * t)⁻¹ = -(b * c) * (e * (1 - c * (a + b * t)))⁻¹ := by
    rw [e2]; field_simp
  rw [← e1] at H2 h5 e3
  have H3 := H2.comp t ((((hasDerivAt_id' t).const_mul (b * c)).fun_neg).const_add (1 + -(a * c)))
  refine (((H3.fun_mul H).mul_const e⁻¹).fun_add (H1.const_mul (b * e⁻¹))).congr_deriv ?_
  simp only [Function.comp]
  rw [e3]
  generalize 1 + -(a * c) + -(b * c * t) = w at *
  generalize Lis 2 _ = v1
  generalize I.ln w = v2
  field_simp
  ring

/-- RUBI 8.8 #11, over ℝ. -/
theorem rubi08_08Rule012PolylogOfLinearOverLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule012PolylogOfLinearOverLinearReduction.heads rubi08_08Rule012PolylogOfLinearOverLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule012PolylogOfLinearOverLinearReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule012PolylogOfLinearOverLinearReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule012PolylogOfLinearOverLinearReduction.heads])))
      (Section08_08.hasDerivAt_ln_at_one_sub_real E)⟩

/-- RUBI 8.8 #11, over ℂ. -/
theorem rubi08_08Rule012PolylogOfLinearOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule012PolylogOfLinearOverLinearReduction.heads rubi08_08Rule012PolylogOfLinearOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule012PolylogOfLinearOverLinearReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule012PolylogOfLinearOverLinearReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_08Rule012PolylogOfLinearOverLinearReduction.heads])))
      (Section08_08.hasDerivAt_ln_at_one_sub_complex E)⟩

/-- RUBI 8.8 #13, in any interpretation with these laws. -/
theorem rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis) (hone : ∀
    z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction])
    simpa [rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((hasDerivAt_const_add_const_mul (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have he : e ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) m := ‹_›
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  obtain ⟨hq, H2⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (H1.const_mul (b * ((m + 1)⁻¹ * e⁻¹)))).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

/-- RUBI 8.8 #13, over ℝ. -/
theorem rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.heads rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.heads])))
      (Section08_08.hasDerivAt_ln_at_one_sub_real E)⟩

/-- RUBI 8.8 #13, over ℂ. -/
theorem rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.heads rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_08Rule014LinearPowerTimesPolylogOfLinearReduction.heads])))
      (Section08_08.hasDerivAt_ln_at_one_sub_complex E)⟩

/-- RUBI 8.8 #14 with the added condition, in any interpretation with these laws. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (pl :
    PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.conditions rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.body
        rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.result rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    pl.head, pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hm : (k : 𝕜) + 1 ≠ 0 := fun h => ‹¬(k : 𝕜) = -1› (eq_neg_of_add_eq_zero_left h)
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x (k : 𝕜) := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) p := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * P.pow (a + b * x) p ∈ DLis := ‹_›
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : ∀ᶠ x in 𝓝 t, P.powDefined x ((k : 𝕜) + 1) :=
    eventually_pow_defined_of_int_shift K (u := fun v => v) 1 hx (by push_cast; rfl)
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) :=
    hp.mono fun x h => .inl (K.ne_zero _ _ h)
  have h3 : ∀ u : 𝕜, u ≠ 0 → P.powDefined u ((k : 𝕜) + 1) := fun u h => e2 ▸ K.int_defined _ _ h
  have h4 := h3 a ha
  have h5 := h3 b hb
  have h6 := K.int_defined b k hb
  have h7 : ¬P.pow b ((k : 𝕜) + 1) = 0 := A.ne_zero _ _ h5
  have h8 : ¬P.pow b (k : 𝕜) = 0 := A.ne_zero _ _ h6
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hx0 := K.ne_zero _ _ hx.self_of_nhds
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  have H := pl.hasDerivAt_affine_pow K (s := n + -1) hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)
  rw [neg_add_cancel_right] at H
  have H2 := K.hasDerivAt_pow_div h1.self_of_nhds
  refine (((((H2.const_mul (P.pow b ((k : 𝕜) + 1))).add_const (-P.pow a ((k : 𝕜) + 1))).fun_mul
    H).mul_const ((P.pow b ((k : 𝕜) + 1))⁻¹ * ((k : 𝕜) + 1)⁻¹)).fun_add
      (H1.const_mul (p * ((P.pow b (k : 𝕜))⁻¹ * ((k : 𝕜) + 1)⁻¹)))).congr_deriv ?_
  have hq1 : P.pow t ((k : 𝕜) + 1) = P.pow t (k : 𝕜) * t := by
    simpa using K.pow_add_int t (k : 𝕜) 1 hx0
  have hq2 : P.pow b ((k : 𝕜) + 1) = P.pow b (k : 𝕜) * b := by
    simpa using K.pow_add_int b (k : 𝕜) 1 hb
  rw [hq1, hq2]
  field_simp
  ring

/-- RUBI 8.8 #14 with the added condition, over ℝ. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.heads
    rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.heads, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.heads, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction.heads])))⟩

/-- RUBI 8.8 #14 with the added condition, over ℂ. -/
theorem rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.heads
    rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.heads, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReductionNondegenerate.heads, rubi08_08Rule016XPowerTimesPolylogOfLinearPowerReduction.heads])))⟩

/-- RUBI 8.8 #15, in any interpretation with these laws. -/
theorem rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (pl : PolyLogDerivativeLaws I Lis
    DLis) (hone : ∀ z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction])
    simpa [rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "g" = g, env "h" = h, env "f" = f, env "d" = d, env "e" = e, env "n" = n, env "c" =
      c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((hasDerivAt_const_add_const_mul (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (f * P.pow (d + e * x) n) := ‹_›
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hn.mono fun x h => .inl (K.ne_zero _ _ h)
  have hu0 := K.ne_zero _ _ hn.self_of_nhds
  have hln0 := L.ln_ne _ hl.self_of_nhds
  have hf0 := left_ne_zero_of_mul hln0
  have hT0 := right_ne_zero_of_mul hln0
  have H2 : HasDerivAt (fun v => g + h * I.ln (f * P.pow (d + e * v) n))
      (h * (n * e * (d + e * t)⁻¹)) t := by
    refine ((((L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_affine_pow_div hn.self_of_nhds).const_mul
      f)).const_mul h).const_add g).congr_deriv ?_
    field_simp
  refine ⟨by from_hyps, fun Φ H3 H4 => ⟨by from_hyps, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul H2).fun_mul H).fun_add (H3.const_mul b))).fun_add
    ((H4.const_mul (e * h * n)).fun_neg)).congr_deriv ?_
  simp only [Function.comp]
  generalize I.ln (f * _) = v1
  generalize I.ln (1 + _ + _) = v2
  generalize Lis 2 _ = v3
  field_simp
  ring

/-- RUBI 8.8 #15, over ℝ. -/
theorem rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads])))
      (Section08_08.hasDerivAt_ln_at_one_sub_real E)⟩

/-- RUBI 8.8 #15, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) (by simp [AllHeadsHaveMeaning, rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction]) (by simp [rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction]) (by simp [rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction]) (by decide) (by decide))
    fun E hE => rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi08_08Rule017LinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads]))) fun z hz =>
        ⟨one_sub_mem_slitPlane_of_mem_polyLogPlane hz, (LogDerivativeLaws.complex_away_from_log_cut E).ln _ (one_sub_mem_slitPlane_of_mem_polyLogPlane hz)⟩

/-- RUBI 8.8 #18, in any interpretation with these laws. -/
theorem rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (pl : PolyLogDerivativeLaws I Lis
    DLis) (hone : ∀ z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction])
    simpa [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "g" = g, env "h" = h, env "f" = f, env "d" = d, env "e" = e, env "n" =
      n, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((hasDerivAt_const_add_const_mul (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (f * P.pow (d + e * x) n) := ‹_›
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hn.mono fun x h => .inl (K.ne_zero _ _ h)
  have hu0 := K.ne_zero _ _ hn.self_of_nhds
  have hln0 := L.ln_ne _ hl.self_of_nhds
  have hf0 := left_ne_zero_of_mul hln0
  have hT0 := right_ne_zero_of_mul hln0
  have H2 : HasDerivAt (fun v => g + h * I.ln (f * P.pow (d + e * v) n))
      (h * (n * e * (d + e * t)⁻¹)) t := by
    refine ((((L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_affine_pow_div hn.self_of_nhds).const_mul
      f)).const_mul h).const_add g).congr_deriv ?_
    field_simp
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hm : (k : 𝕜) + 1 ≠ 0 := fun h => ‹¬(k : 𝕜) = -1› (eq_neg_of_add_eq_zero_left h)
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x (k : 𝕜) := ‹_›
  have h4 : ∀ᶠ x in 𝓝 t, P.powDefined x ((k : 𝕜) + 1) :=
    eventually_pow_defined_of_int_shift K (u := fun v => v) 1 hx (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H3 H4 => ⟨by from_hyps, ?_⟩⟩
  have hx0 := K.ne_zero _ _ hx.self_of_nhds
  have hq1 : P.pow t ((k : 𝕜) + 1) = P.pow t (k : 𝕜) * t := by
    simpa using K.pow_add_int t (k : 𝕜) 1 hx0
  refine ((((((K.hasDerivAt_pow_div h4.self_of_nhds).fun_mul H2).fun_mul H).mul_const
    ((k : 𝕜) + 1)⁻¹).fun_add (H3.const_mul (b * ((k : 𝕜) + 1)⁻¹))).fun_add
      ((H4.const_mul (e * h * n * ((k : 𝕜) + 1)⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, hq1]
  generalize I.ln (f * _) = v1
  generalize I.ln (1 + _ + _) = v2
  generalize Lis 2 _ = v3
  field_simp
  ring

/-- RUBI 8.8 #18, over ℝ. -/
theorem rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads])))
      (Section08_08.hasDerivAt_ln_at_one_sub_real E)⟩

/-- RUBI 8.8 #18, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) (by simp [AllHeadsHaveMeaning, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction]) (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction]) (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction]) (by decide) (by decide))
    fun E hE => rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction.heads]))) fun z hz =>
        ⟨one_sub_mem_slitPlane_of_mem_polyLogPlane hz, (LogDerivativeLaws.complex_away_from_log_cut E).ln _ (one_sub_mem_slitPlane_of_mem_polyLogPlane hz)⟩

end

end OSR.Rubi
