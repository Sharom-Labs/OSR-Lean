module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.Lemmas
public import OSR.Rubi.Chapter08.Section08_03.LemmasExpIntegralERecurrence
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.LogIntegral
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.ProofsAgainstShiftedEiPowers -- shake: keep (export discovers the theorem here)
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutBody
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

By parts and by the recurrence of `ExpIntegralE[n, z]` in `n`; `ExpIntegralEi` and `LogIntegral` of
a
logarithm. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ei Li : 𝕜 → 𝕜} {DE DL : Set 𝕜} {Eₙ : 𝕜 → 𝕜 → 𝕜} {DEₙ : 𝕜 → Set 𝕜}

/-- RUBI 8.3 #1 with the added condition, in any interpretation with these laws. -/
theorem rubi08_03Rule001ExpIntegralEClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ec : Section08_03.ExponentialIntegralEDerivativeLaws I Eₙ
    DEₙ) (es : Section08_03.ExponentialIntegralERecurrenceLaws I Eₙ DEₙ) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.conditions rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.body
        rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi08_03Rule001ExpIntegralEClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head,
    ec.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hb, hn⟩ := hcs
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ (n + 1) := hF.mono fun x h => es.succ _ hn _ h
  have H := ((ec.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b)))
  refine ⟨by from_hyps, ((H.mul_const b⁻¹).fun_neg).congr_deriv ?_⟩
  rw [add_neg_cancel_right]
  field_simp

/-- RUBI 8.3 #1 with the added condition, over ℝ. -/
theorem rubi08_03Rule001ExpIntegralEClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.heads
    rubi08_03Rule001ExpIntegralEClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule001ExpIntegralEClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads])))
      (Section08_03.ExponentialIntegralERecurrenceLaws.real E)⟩

/-- RUBI 8.3 #1 with the added condition, over ℂ. -/
theorem rubi08_03Rule001ExpIntegralEClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.heads
    rubi08_03Rule001ExpIntegralEClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule001ExpIntegralEClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_03Rule001ExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads])))
      (Section08_03.ExponentialIntegralERecurrenceLaws.complex E)⟩

/-- RUBI 8.3 #6 with the added condition, in any interpretation with these laws. -/
theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ec : Section08_03.ExponentialIntegralEDerivativeLaws I Eₙ
    DEₙ) (es : Section08_03.ExponentialIntegralERecurrenceLaws I Eₙ DEₙ) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.conditions rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.body
        rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head,
    ec.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hmn : m + n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, b * x ∈ DEₙ n := ‹_›
  have hA : ∀ᶠ x in 𝓝 t, ∀ s, b * x ∈ DEₙ s := hE.mono fun x h => es.pos _ ‹_› _ h
  have h1 : ∀ᶠ x in 𝓝 t, b * x ∈ DEₙ (-m) := hA.mono fun x h => h _
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, ?_⟩
  have hl : ∀ c : 𝕜, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id' t).const_mul c
  have H1 := (ec.deriv _ _ hE.self_of_nhds).comp t (hl b)
  have H2 := (ec.deriv _ _ h1.self_of_nhds).comp t (hl b)
  have H3 := K.hasDerivAt_comp (f := fun v => d * v) h2.self_of_nhds (hl d)
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hq : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  refine (((H3.fun_mul H1).mul_const ((m + n)⁻¹ * d⁻¹)).fun_add
    (((H3.fun_mul H2).mul_const ((m + n)⁻¹ * d⁻¹)).fun_neg)).congr_deriv ?_
  have h3 := es.step _ hA.self_of_nhds (n + -1)
  have h4 := es.step _ hA.self_of_nhds (-m + -1)
  rw [neg_add_cancel_right, mul_comm b t] at h3 h4
  simp only [Function.comp, hq, add_sub_cancel_right]
  field_simp
  linear_combination P.pow (d * t) m * (h4 - h3)

/-- RUBI 8.3 #6 with the added condition, over ℝ. -/
theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.heads
    rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads])))
      (Section08_03.ExponentialIntegralERecurrenceLaws.real E)⟩

/-- RUBI 8.3 #6 with the added condition, over ℂ. -/
theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.heads
    rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormNondegenerate.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads])))
      (Section08_03.ExponentialIntegralERecurrenceLaws.complex E)⟩

/-- RUBI 8.3 #7 with the added condition, in any interpretation with these laws. -/
theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ec : Section08_03.ExponentialIntegralEDerivativeLaws I Eₙ
    DEₙ) (es : Section08_03.ExponentialIntegralERecurrenceLaws I Eₙ DEₙ) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.conditions rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.body
        rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.result rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    ec.head, ec.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ n := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ (n + 1) := hE.mono fun x h => es.succ _ ‹¬n = 0› _ h
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + -1) :=
    eventually_pow_defined_of_int_shift K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (ec.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine ((((H2.fun_mul H).mul_const b⁻¹).fun_neg).fun_add
    (H1.const_mul (d * m * b⁻¹))).congr_deriv ?_
  simp only [Function.comp, add_neg_cancel_right]
  field_simp
  ring

/-- RUBI 8.3 #7 with the added condition, over ℝ. -/
theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.heads
    rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads])))
      (Section08_03.ExponentialIntegralERecurrenceLaws.real E)⟩

/-- RUBI 8.3 #7 with the added condition, over ℂ. -/
theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.heads
    rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionNondegenerate.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads])))
      (Section08_03.ExponentialIntegralERecurrenceLaws.complex E)⟩

/-- RUBI 8.3 #8, in any interpretation with these laws. -/
theorem rubi08_03Rule008LinearPowerTimesExpIntegralEReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ec : Section08_03.ExponentialIntegralEDerivativeLaws I Eₙ DEₙ) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.conditions rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.body rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.result rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule008LinearPowerTimesExpIntegralEReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ec.head, ec.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ n := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ (n + -1) := hE.mono fun x h => ec.sub_one _ _ h
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (ec.deriv _ _ hE.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (H1.const_mul (b * ((m + 1)⁻¹ * d⁻¹)))).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

/-- RUBI 8.3 #8, over ℝ. -/
theorem rubi08_03Rule008LinearPowerTimesExpIntegralEReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.heads rubi08_03Rule008LinearPowerTimesExpIntegralEReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule008LinearPowerTimesExpIntegralEReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.heads])))⟩

/-- RUBI 8.3 #8, over ℂ. -/
theorem rubi08_03Rule008LinearPowerTimesExpIntegralEReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.heads rubi08_03Rule008LinearPowerTimesExpIntegralEReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule008LinearPowerTimesExpIntegralEReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_03Rule008LinearPowerTimesExpIntegralEReduction.heads])))⟩

/-- RUBI 8.3 #22 at a point near which the powers of `e x` in the result have values, in any
interpretation with these laws. -/
theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    (L : LogDerivativeLaws I) (ei : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE)
    (he : ∀ u w, I.lnDefined u → P.powDefined u w ∧ P.pow u w = I.exp (I.ln u * w))
    (hDE : ∀ z ∈ DE, z ≠ 0)
    {env : String → 𝕜} {t : 𝕜} (hcs : ∀ c ∈ rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.body)
    (hq : ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "b" * env "d" * env "n") ∧
      P.powDefined (env "e" * x) (env "m" + env "b" * env "d" * env "n")) :
    (∀ i ∈ rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.integrals, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.integrals,
          HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env "x" t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v)
            rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.result) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v)
              rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.result) (evalWithPowers I P (Function.update env "x" t) rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.body) t := by
  simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    ei.head, ei.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" =
      n at *
  casesm* _ ∧ _
  have he0 : e ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * P.pow x n) (b * d) := hl.mono fun x h => (he _ _ h).1
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  have h4 := hq.mono fun _ h => h.1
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
  have hP2 := (A.add _ m (b * d * n) hp.self_of_nhds h4.self_of_nhds).2
  have hD : ∀ᶠ x in 𝓝 t, d * (a + b * I.ln (c * P.pow x n)) ∈ DE := ‹_›
  have h5 := hq.mono fun _ h => h.2
  have h6 : ∀ᶠ x in 𝓝 t, ¬a + b * I.ln (c * P.pow x n) = 0 ∨
      P.powDefined (a + b * I.ln (c * P.pow x n)) (-1) :=
    hD.mono fun x h => .inl (right_ne_zero_of_mul (hDE _ h))
  have h7 : ∀ᶠ x in 𝓝 t, ¬m + 1 = 0 ∧ ¬P.pow (e * x) (b * d * n) = 0 ∨
      P.powDefined ((m + 1) * P.pow (e * x) (b * d * n)) (-1) :=
    h4.mono fun x h => .inl ⟨hm, A.ne_zero _ _ h⟩
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hu0 := right_ne_zero_of_mul (hDE _ hD.self_of_nhds)
  have D4 := ei.hasDerivAt_comp_linear_ln_monomial K L hn.self_of_nhds hl.self_of_nhds hD.self_of_nhds (hDE _ hD.self_of_nhds)
  have hX : I.exp (d * (a + b * I.ln (c * P.pow t n))) =
      I.exp (a * d) * P.pow (c * P.pow t n) (b * d) := by
    rw [(he _ _ hl.self_of_nhds).2, ← C.exp_add]
    congr 1
    ring
  refine (((D1.fun_mul D4).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    ((((D3.const_mul (b * n * I.exp (a * d))).fun_mul ((D2.fun_inv hq0).mul_const
      (m + 1)⁻¹)).fun_mul H1).fun_neg)).congr_deriv ?_
  have hq1 := hq0
  rw [hX, hP1, hP2]
  generalize P.pow (c * P.pow t n) (b * d) = v1 at *
  generalize P.pow (e * t) (b * d * n) = v2 at *
  generalize Ei _ = v3
  generalize a + b * I.ln (c * P.pow t n) = v4 at *
  field_simp
  ring


/-- `(e x)^m` has a value where the integrand has. -/
theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined {env : String → 𝕜} {t : 𝕜}
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.body) :
    ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "m") := hF.mono fun x h => by
  simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, I.toInt?_eq] at h
  exact h.1

/-- RUBI 8.3 #22 with the added condition, over ℝ. -/
theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate.heads
    rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate.heads, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads, Heads.expIntegralEi],
      fun E hE env hcs t hF => ?_⟩
  have hm : ∀ k : ℤ, env "m" ≠ k := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] using
      hcs (.nint (.var "m")) (by simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate])
  exact rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
    (LogDerivativeLaws.real_with_heads E)
    (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real (hE.of_single_head (by simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate.heads, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads])))
    (fun u w (h : 0 < u) => ⟨.inl h, Real.rpow_def_of_pos h w⟩) (fun _ h => h)
    (fun c h => hcs c (by simp only [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons] at h ⊢; tauto)) hF
    ((rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined hF).mono fun _ h => have h := fun q => (InverseAndHalfIntegerPowerLaws.real E).any _ _ q hm h
      ⟨h _, h _⟩)

/-- `ExpIntegralEi` in `complexAwayFromLogCut`. -/
theorem Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complexAwayFromLogCut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.expIntegralEi]) :
    IntegralFunctionDerivativeLaws (complexAwayFromLogCut E) ⟨"rubi1", "ExpIntegralEi"⟩ Heads.complexExpIntegralEi (complexAwayFromLogCut E).exp
      Complex.slitPlane :=
  let L := expIntegralEi_integralFunctionDerivativeLaws_complex hE
  ⟨L.head, L.dom, L.deriv⟩

/-- RUBI 8.3 #22 over ℂ, off the branch cuts of `ln(c x^n)` and `(e x)^(b d n)`. -/
theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_restricted_integrand (by decide) (by simp [AllHeadsHaveMeaning, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads, Heads.expIntegralEi])
      (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E hE => reductionHoldsForAllExponents_undefinedOnBranchCutsOf pow_defined_half_complexAwayFromLogCut_iff fun env hcs t hF => ?_
  have hsl : ∀ᶠ v in 𝓝 t, env "e" * v ∈ Complex.slitPlane := hF.mono fun v h => by
    have h := (h.2 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    simpa [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction, CalculusRule.awayFromBranchCuts, evalWithPowers] using h
  exact rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (TrigAndExpLaws.complex_away_from_log_cut E)
    (LogDerivativeLaws.complex_away_from_log_cut E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complexAwayFromLogCut (hE.of_single_head (by simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads])))
    (pow_eq_exp_ln_mul_complexAwayFromLogCut E) (fun _ h => Complex.slitPlane_ne_zero h) hcs (hF.mono fun _ h => h.1)
    (hsl.mono fun _ h => ⟨.inl h, .inl h⟩)

/-- RUBI 8.3 #22 for an integer `b d n`, over ℂ off the branch cut of `ln(c x^n)`. -/
theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase.heads
    rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase.heads, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads,
      Heads.expIntegralEi])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hF => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, env "b" * env "d" * env "n" = k := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] using hcs
      (.int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))) (by simp
          [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase])
  exact rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (TrigAndExpLaws.complex_away_from_log_cut E)
    (LogDerivativeLaws.complex_away_from_log_cut E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complexAwayFromLogCut (hE.of_single_head (by simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase.heads,
        rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads])))
    (pow_eq_exp_ln_mul_complexAwayFromLogCut E) (fun _ h => Complex.slitPlane_ne_zero h)
    (fun c h => hcs c (by simp only [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionIntegerShiftCase, List.mem_cons] at h ⊢; tauto)) hF
    ((rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined hF).mono fun _ h => by
      have h0 := (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h
      rw [hk]
      exact ⟨.inr ⟨h0, k, rfl⟩, (InterpretationLaws.complex_away_from_log_cut E).pow.defined_of_eq_add_int k h rfl⟩)

/-- RUBI 8.3 #23, in any interpretation with these laws. -/
theorem rubi08_03Rule024LogIntegralClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ei : IntegralFunctionDerivativeLaws I ⟨"rubi1",
    "ExpIntegralEi"⟩ Ei I.exp DE) (li : LogarithmIntegralDerivativeLaws I Li DL) (hX : ∀ z ∈ DL, 2 * I.ln z ∈ DE ∧
    I.exp (2 * I.ln z) = z ^ 2) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule024LogIntegralClosedForm.conditions rubi08_03Rule024LogIntegralClosedForm.body rubi08_03Rule024LogIntegralClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_03Rule024LogIntegralClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ei.head, ei.dom, li.head,
    li.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := hcs
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (a + b * x) := hF.mono fun x h => (li.ln _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, 2 * I.ln (a + b * x) ∈ DE := hF.mono fun x h => (hX _ h).1
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨-, h3, h4, h5⟩ := li.ln _ hF.self_of_nhds
  have ha := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  obtain ⟨g, hg, hg'⟩ := ei.deriv _ h2.self_of_nhds
  have H1 := ha.fun_mul ((li.deriv _ hF.self_of_nhds).comp t ha)
  have H2 := hg.comp t ((h4.comp t ha).const_mul 2)
  refine ((H1.mul_const b⁻¹).fun_add ((H2.mul_const b⁻¹).fun_neg)).congr_deriv ?_
  rw [(hX _ hF.self_of_nhds).2] at hg'
  have hg2 : g = (a + b * t) ^ 2 * (2 * I.ln (a + b * t))⁻¹ := by
    rw [← hg', mul_inv_cancel_right₀ (mul_ne_zero two_ne_zero h3)]
  simp only [Function.comp, hg2]
  field_simp
  ring

/-- RUBI 8.3 #23, over ℝ. -/
theorem rubi08_03Rule024LogIntegralClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule024LogIntegralClosedForm.heads rubi08_03Rule024LogIntegralClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule024LogIntegralClosedForm.heads, Heads.expIntegralEi, Heads.logIntegral],
    fun E hE => rubi08_03Rule024LogIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real (hE.of_single_head (by simp [rubi08_03Rule024LogIntegralClosedForm.heads]))) (LogarithmIntegralDerivativeLaws.real
          (hE.of_single_head (by simp [rubi08_03Rule024LogIntegralClosedForm.heads])))
      (Section08_03.two_mul_ln_ne_zero_and_exp_eq_sq_real E)⟩

/-- RUBI 8.3 #23, over ℂ. -/
theorem rubi08_03Rule024LogIntegralClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule024LogIntegralClosedForm.heads rubi08_03Rule024LogIntegralClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule024LogIntegralClosedForm.heads, Heads.expIntegralEi, Heads.logIntegral],
    fun E hE => rubi08_03Rule024LogIntegralClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (hE.of_single_head (by simp [rubi08_03Rule024LogIntegralClosedForm.heads]))) (LogarithmIntegralDerivativeLaws.complex
          (hE.of_single_head (by simp [rubi08_03Rule024LogIntegralClosedForm.heads])))
      (Section08_03.two_mul_ln_mem_slitPlane_and_exp_eq_sq E)⟩

end

end OSR.Rubi
