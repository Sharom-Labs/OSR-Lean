module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.LemmasGammaAndIncompleteGammaPowers
public import OSR.Rubi.Chapter08.Section08_06.ProofsRules001To017
public import OSR.Rubi.Chapter08.Section08_06.StatedRules010To020
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ExcludedPoints
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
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

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

The rules for `Γ(n, u)`: by parts, by the recurrence in `n`, and by the substitution `u = a + b x`;
and the rules for `PolyGamma[n, a + b x]` and for powers of the gamma function. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ Ψ : 𝕜 → 𝕜 → 𝕜} {DG DΨ : 𝕜 → Set 𝕜} {Gm : 𝕜 → 𝕜} {DGm : Set 𝕜}

/-- RUBI 8.6 #6 with the added condition, in any interpretation with these laws. -/
theorem rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (gc :
    Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.conditions rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.body
        rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hG : ∀ᶠ x in 𝓝 t, b * x ∈ DG n := ‹_›
  have hA : ∀ᶠ x in 𝓝 t, ∀ p, P.powDefined (b * x) p ∧ b * x ∈ DG p :=
    hG.mono fun x h => gp.pos _ ‹_› _ h
  have h1 : ∀ᶠ x in 𝓝 t, b * x ∈ DG (m + n + 1) := hA.mono fun x h => (h _).2
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x) m := hA.mono fun x h => (h _).1
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  have h4 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬m + 1 = 0) ∧ ¬P.pow (b * x) m = 0 ∨
      P.powDefined (b * (m + 1) * P.pow (b * x) m) (-1) :=
    h2.mono fun x h => .inl ⟨⟨hb, hm⟩, A.ne_zero _ _ h⟩
  refine ⟨by from_hyps, ?_⟩
  have hl : ∀ c : 𝕜, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id' t).const_mul c
  have hz := K.ne_zero _ _ h2.self_of_nhds
  have hx := right_ne_zero_of_mul hz
  have H1 := (gp.deriv _ _ hG.self_of_nhds hz).2.comp t (hl b)
  have H2 := (gp.deriv _ _ h1.self_of_nhds hz).2.comp t (hl b)
  have H3 := K.hasDerivAt_comp (f := fun v => d * v) h3.self_of_nhds (hl d)
  have H4 := K.hasDerivAt_comp_div (f := fun v => d * v) hp.self_of_nhds (hl d)
  have H5 := K.hasDerivAt_comp_div (f := fun v => b * v) h2.self_of_nhds (hl b)
  have hz0 := A.ne_zero _ _ h2.self_of_nhds
  have hq : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  have hq2 : P.pow (b * t) (m + n) = P.pow (b * t) m * (P.pow (b * t) (n + -1) * (b * t)) := by
    rw [(A.add _ m n (hA.self_of_nhds _).1 (hA.self_of_nhds _).1).2,
      K.pow_eq_pow_mul_zpow (p := n + -1) (q := n) 1 hz (by push_cast; ring), zpow_one]
  refine (((H3.fun_mul H1).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add (((H4.fun_mul H2).fun_mul
    ((H5.fun_inv hz0).mul_const ((m + 1)⁻¹ * b⁻¹))).fun_neg)).congr_deriv ?_
  simp only [Function.comp, add_sub_cancel_right, add_neg_cancel_right, hq, hq2]
  generalize P.pow (b * t) m = v1 at *
  generalize P.pow (d * t) m = v2 at *
  field_simp
  ring

/-- RUBI 8.6 #6 with the added condition, over ℝ. -/
theorem rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.heads
    rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.heads, rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.heads, rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E)⟩

/-- RUBI 8.6 #6 with the added condition, over ℂ. -/
theorem rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.heads
    rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.heads, rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.heads,
          rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E)⟩

/-- RUBI 8.6 #7, in any interpretation with these laws. -/
theorem rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.conditions rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.body rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.result rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.integrals
        rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have e1 : ∀ x, c + d * x = d * (a + b * x) * b⁻¹ := fun x => by
    field_simp
    linear_combination ‹b * c + -(a * d) = 0›
  have h1 := nhds_affine hb (Q := fun u => u ∈ DG n) ‹_›
  have h2 : ∀ᶠ x in 𝓝 (a + b * t), P.powDefined (d * x * b⁻¹) m :=
    nhds_affine hb (Q := fun u => P.powDefined (d * u * b⁻¹) m)
      ((‹∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m›).mono fun x h => e1 x ▸ h)
  refine ⟨⟨⟨.inl hb, h2⟩, h1⟩, fun Φ H1 => ⟨.inl hb, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul b⁻¹).congr_deriv ?_
  rw [e1]
  field_simp

/-- RUBI 8.6 #7, over ℝ. -/
theorem rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.heads rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.heads])))⟩

/-- RUBI 8.6 #7, over ℂ. -/
theorem rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.heads rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.heads])))⟩

/-- RUBI 8.6 #8, in any interpretation with these laws. -/
theorem rubi08_06Rule009IncompleteGammaOverLinearExpansion_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (gc :
    Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG) :
    rubi08_06Rule009IncompleteGammaOverLinearExpansion.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_06Rule009IncompleteGammaOverLinearExpansion])
    simpa [rubi08_06Rule009IncompleteGammaOverLinearExpansion, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_06Rule009IncompleteGammaOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  casesm* _ ∧ _
  have hG : ∀ᶠ x in 𝓝 t, a + b * x ∈ DG n := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have hy : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (n + -1) :=
    (hG.and hz).mono fun x h => (gp.deriv _ _ h.1 h.2).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬I.exp (a + b * x) = 0 ∨
      P.powDefined ((c + d * x) * I.exp (a + b * x)) (-1) :=
    hy.mono fun x h => .inl ⟨K.ne_zero_of_ne_zero_or_powDefined_neg_one h, C.exp_ne _⟩
  have h3 : ∀ x, a + b * x ∈ DG (n + -1) := fun x => gc.sub_one _
    (‹∃ k : ℤ, n = k›.imp fun k h => (I.toInt?_eq _ _).2 h) ‹I.lt 1 n› _
  refine ⟨⟨⟨h1, h2⟩, .of_forall h3, hy⟩, fun Φ H1 H2 => (H1.fun_add (H2.const_mul _)).congr_deriv
      ?_⟩
  have h4 := gp.step _ _ (h3 t) hz.self_of_nhds
  rw [neg_add_cancel_right] at h4
  rw [h4, C.exp_neg]
  have h5 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.self_of_nhds
  have h6 := C.exp_ne (a + b * t)
  field_simp
  ring

/-- RUBI 8.6 #8, over ℝ. -/
theorem rubi08_06Rule009IncompleteGammaOverLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule009IncompleteGammaOverLinearExpansion.heads rubi08_06Rule009IncompleteGammaOverLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule009IncompleteGammaOverLinearExpansion.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule009IncompleteGammaOverLinearExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule009IncompleteGammaOverLinearExpansion.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E)⟩

/-- RUBI 8.6 #8, over ℂ. -/
theorem rubi08_06Rule009IncompleteGammaOverLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule009IncompleteGammaOverLinearExpansion.heads rubi08_06Rule009IncompleteGammaOverLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule009IncompleteGammaOverLinearExpansion.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule009IncompleteGammaOverLinearExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule009IncompleteGammaOverLinearExpansion.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E)⟩

/-- RUBI 8.6 #23, in any interpretation with these laws. -/
theorem rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (gc :
    Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG) :
    rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction])
    simpa [rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hG : ∀ᶠ x in 𝓝 t, a + b * x ∈ DG n := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (n + -1) :=
    (hG.and hz).mono fun x h => (gp.deriv _ _ h.1 h.2).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬I.exp (a + b * x) = 0 ∨ P.powDefined (I.exp (a + b * x)) (-1) :=
    .of_forall fun x => .inl (C.exp_ne _)
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (gp.deriv _ _ hG.self_of_nhds hz.self_of_nhds).2.comp t
    (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (H1.const_mul (b * ((m + 1)⁻¹ * d⁻¹)))).congr_deriv ?_
  simp only [Function.comp, C.exp_neg]
  have h6 := C.exp_ne (a + b * t)
  field_simp
  ring

/-- RUBI 8.6 #23, over ℝ. -/
theorem rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E)⟩

/-- RUBI 8.6 #23, over ℂ. -/
theorem rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E)⟩

/-- RUBI 8.6 #13 with the added condition, in any interpretation with these laws. -/
theorem rubi08_06Rule015PolygammaClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pg : Section08_06.PolyGammaDerivativeLaws I Ψ
    DΨ) (hs : ∀ n, n ≠ 0 → ∀ z ∈ DΨ n, z ∈ DΨ (n + -1)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule015PolygammaClosedFormNondegenerate.conditions rubi08_06Rule015PolygammaClosedFormNondegenerate.body
        rubi08_06Rule015PolygammaClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi08_06Rule015PolygammaClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pg.head,
    pg.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hb, hn⟩ := hcs
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DΨ (n + -1) := hF.mono fun x h => hs _ hn _ h
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  refine ⟨by from_hyps, (H.mul_const b⁻¹).congr_deriv ?_⟩
  rw [neg_add_cancel_right]
  field_simp

/-- RUBI 8.6 #13 with the added condition, over ℝ. -/
theorem rubi08_06Rule015PolygammaClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule015PolygammaClosedFormNondegenerate.heads
    rubi08_06Rule015PolygammaClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule015PolygammaClosedFormNondegenerate.heads, rubi08_06Rule015PolygammaClosedForm.heads, Heads.polyGamma],
    fun E hE => rubi08_06Rule015PolygammaClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_06.PolyGammaDerivativeLaws.real (by simp [rubi08_06Rule015PolygammaClosedFormNondegenerate.heads, rubi08_06Rule015PolygammaClosedForm.heads]) hE)
      Section08_06.realPolyGammaDomain_sub_one⟩

/-- RUBI 8.6 #13 with the added condition, over ℂ. -/
theorem rubi08_06Rule015PolygammaClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule015PolygammaClosedFormNondegenerate.heads
    rubi08_06Rule015PolygammaClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule015PolygammaClosedFormNondegenerate.heads, rubi08_06Rule015PolygammaClosedForm.heads, Heads.polyGamma],
    fun E hE => rubi08_06Rule015PolygammaClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_06.PolyGammaDerivativeLaws.complex (by simp [rubi08_06Rule015PolygammaClosedFormNondegenerate.heads, rubi08_06Rule015PolygammaClosedForm.heads]) hE)
      Section08_06.polyGammaDomain_sub_one⟩

/-- RUBI 8.6 #14 with the added condition, in any interpretation with these laws. -/
theorem rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pg : Section08_06.PolyGammaDerivativeLaws I Ψ
    DΨ) (hs : ∀ n, n ≠ 0 → ∀ z ∈ DΨ n, z ∈ DΨ (n + -1)) :
    ReductionHoldsForAllExponents I P "x" rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.conditions rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.body
        rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.result rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    pg.head, pg.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, a + b * x ∈ DΨ n := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DΨ (n + -1) := hE.mono fun x h => hs _ ‹¬n = 0› _ h
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + -1) :=
    eventually_pow_defined_of_int_shift K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const b⁻¹).fun_add
    ((H1.const_mul (d * m * b⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, neg_add_cancel_right]
  field_simp
  ring

/-- RUBI 8.6 #14 with the added condition, over ℝ. -/
theorem rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.heads
    rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads, Heads.polyGamma],
    fun E hE => rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_06.PolyGammaDerivativeLaws.real (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads]) hE)
      Section08_06.realPolyGammaDomain_sub_one⟩

/-- RUBI 8.6 #14 with the added condition, over ℂ. -/
theorem rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.heads
    rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads, Heads.polyGamma],
    fun E hE => rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_06.PolyGammaDerivativeLaws.complex (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionNondegenerate.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads]) hE)
      Section08_06.polyGammaDomain_sub_one⟩

/-- RUBI 8.6 #17, in any interpretation with these laws. -/
theorem rubi08_06Rule019GammaPowerTimesPolygammaClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (gm : Section08_06.GammaDerivativeLaws I Gm DGm Ψ) (pg :
    Section08_06.PolyGammaDerivativeLaws I Ψ DΨ) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.conditions rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.body rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_06Rule019GammaPowerTimesPolygammaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gm.head, gm.dom, pg.head,
    pg.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DGm := ‹_›
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (Gm (a + b * x)) n := ‹_›
  have H := K.hasDerivAt_comp_div (f := fun v => Gm (a + b * v)) h2.self_of_nhds
    ((gm.deriv _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b)))
  refine ⟨by from_hyps, (H.mul_const (n⁻¹ * b⁻¹)).congr_deriv ?_⟩
  have h3 := K.ne_zero _ _ h2.self_of_nhds
  field_simp

/-- RUBI 8.6 #17, over ℝ. -/
theorem rubi08_06Rule019GammaPowerTimesPolygammaClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads rubi08_06Rule019GammaPowerTimesPolygammaClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rubi08_06Rule019GammaPowerTimesPolygammaClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_06.GammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads]))) (Section08_06.PolyGammaDerivativeLaws.real (by simp
          [rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads]) hE)⟩

/-- RUBI 8.6 #17, over ℂ. -/
theorem rubi08_06Rule019GammaPowerTimesPolygammaClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads rubi08_06Rule019GammaPowerTimesPolygammaClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rubi08_06Rule019GammaPowerTimesPolygammaClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_06.GammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads]))) (Section08_06.PolyGammaDerivativeLaws.complex (by
          simp [rubi08_06Rule019GammaPowerTimesPolygammaClosedForm.heads]) hE)⟩

/-- RUBI 8.6 #24, in any interpretation with these laws. -/
theorem rubi08_06Rule020GammaPowerTimesPolygammaClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (gm : Section08_06.GammaDerivativeLaws I Gm DGm Ψ) (pg :
    Section08_06.PolyGammaDerivativeLaws I Ψ DΨ) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.conditions rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.body rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_06Rule020GammaPowerTimesPolygammaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gm.head, gm.dom, pg.head,
    pg.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c at *
  casesm* _ ∧ _
  subst c
  have hb : b ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x + 1 ∈ DGm := ‹_›
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (Gm (a + b * x + 1)) n := ‹_›
  have H := K.hasDerivAt_comp_div (f := fun v => Gm (a + b * v + 1)) h2.self_of_nhds
    ((gm.deriv _ h1.self_of_nhds).comp t ((hasDerivAt_const_add_const_mul (a := a) (b := b)).add_const 1))
  refine ⟨by from_hyps, (H.mul_const (n⁻¹ * b⁻¹)).congr_deriv ?_⟩
  have h3 := K.ne_zero _ _ h2.self_of_nhds
  rw [show a + 1 + b * t = a + b * t + 1 by ring]
  field_simp

/-- RUBI 8.6 #24, over ℝ. -/
theorem rubi08_06Rule020GammaPowerTimesPolygammaClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads rubi08_06Rule020GammaPowerTimesPolygammaClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rubi08_06Rule020GammaPowerTimesPolygammaClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_06.GammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads]))) (Section08_06.PolyGammaDerivativeLaws.real (by simp
          [rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads]) hE)⟩

/-- RUBI 8.6 #24, over ℂ. -/
theorem rubi08_06Rule020GammaPowerTimesPolygammaClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads rubi08_06Rule020GammaPowerTimesPolygammaClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rubi08_06Rule020GammaPowerTimesPolygammaClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_06.GammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads]))) (Section08_06.PolyGammaDerivativeLaws.complex (by
          simp [rubi08_06Rule020GammaPowerTimesPolygammaClosedForm.heads]) hE)⟩

/-- RUBI 8.6 #20 at a point near which the powers of `e x` in the result have values, in any
interpretation with these laws. -/
theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    (L : LogDerivativeLaws I) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (he : ∀ u w, I.lnDefined u → P.powDefined u w ∧ P.pow u w = I.exp (I.ln u * w))
    {env : String → 𝕜} {t : 𝕜} (hcs : ∀ c ∈ rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.conditions, ConditionHoldsWithPowers I P env c)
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
  simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "p" = p, env "d" = d, env "a" = a, env "b" = b, env "c" =
      c, env "n" = n at *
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

/-- `d (a + b ln(c x^n))` is defined near `t` where the integrand is, and it is not constant. -/
theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_excluded_points_isolated [CharZero 𝕜] (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) {es : List Condition}
    (h0 : ∀ c ∈ [Condition.ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0)],
        c ∈ es) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" es rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.body rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.excluded := by
  intro env hcs t hF p hp
  obtain rfl := List.mem_singleton.1 hp
  have hd : env "d" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs _ (h0 (.ne (.var "d")
      (.int 0)) (by simp))
  have hb : env "b" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs _ (h0 (.ne (.var "b")
      (.int 0)) (by simp))
  have hn : env "n" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs _ (h0 (.ne (.var "n")
      (.int 0)) (by simp))
  simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, I.toInt?_eq] at hF ⊢
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := hF
  have h3 := eventually_ne_zero_log K L (a := env "a") hb hn h1.self_of_nhds h2.self_of_nhds
  exact ⟨⟨h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds⟩, hd, h3⟩

/-- Away from the excluded points `d (a + b ln(c x^n))` is not 0. -/
theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_eventually_d_mul_linear_in_log_ne_zero {env : String → 𝕜} {t : 𝕜} {F : Expr}
    (hF : ExcludedExpressionsNonzeroNear I P env "x" t F rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.excluded) :
    ∀ᶠ x in 𝓝 t, env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) ≠ 0 :=
  hF.mono fun v h => by
    have h := (h.2 _ (List.mem_singleton.2 rfl)).2
    simpa [evalWithPowers] using h

/-- `(e x)^m` has a value where the integrand has. -/
theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined {env : String → 𝕜} {t : 𝕜}
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.body) :
    ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "m") := hF.mono fun x h => by
  simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, I.toInt?_eq] at h
  exact h.1

/-- RUBI 8.6 #20 with the added condition, over ℝ. -/
theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate.heads
    rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate.heads, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads, Heads.incompleteGamma],
      fun E hE => ⟨rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_excluded_points_isolated (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate]), reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩⟩
  have hm : ∀ k : ℤ, env "m" ≠ k := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] using
      hcs (.nint (.var "m")) (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate])
  have hF1 := hF.mono fun _ h => h.1
  exact rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
    (LogDerivativeLaws.real_with_heads E)
    (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate.heads, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads])))
    (Section08_06.IncompleteGammaPowerLaws.real E) (fun u w (h : 0 < u) => ⟨.inl h, Real.rpow_def_of_pos h w⟩)
    (fun c h => hcs c (by simp only [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate,
        List.mem_cons] at h ⊢; tauto)) hF1
    (rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_eventually_d_mul_linear_in_log_ne_zero hF)
    ((rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined hF1).mono fun _ h => have h := fun q => (InverseAndHalfIntegerPowerLaws.real E).any _ _ q hm h
      ⟨h _, h _, h _⟩)

/-- `Gamma[a, z]` in `complexAwayFromLogCut`. -/
theorem Section08_06.IncompleteGammaDerivativeLaws.complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex
    [Heads.incompleteGamma]) :
    IncompleteGammaDerivativeLaws (complexAwayFromLogCut E) complexIncompleteGamma incompleteGammaDomain :=
  let L := complex hE
  ⟨L.head, L.dom, L.add_one, L.sub_one, L.step⟩

theorem Section08_06.IncompleteGammaPowerLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) :
    IncompleteGammaPowerLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) complexIncompleteGamma incompleteGammaDomain :=
  let L := complex E
  ⟨L.deriv, L.pos, L.step⟩

/-- RUBI 8.6 #20 over ℂ, off the branch cuts of `ln(c x^n)` and `(e x)^(b d n)`. -/
theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_restricted_integrand (by decide) (by simp [AllHeadsHaveMeaning, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads, Heads.incompleteGamma])
      (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E hE => ⟨fun env hcs t hF => rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_excluded_points_isolated (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
      (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, CalculusRule.awayFromBranchCuts]) env hcs t (eventually_defined_and_off_cut_of_undefinedOnBranchCutsOf pow_defined_half_complexAwayFromLogCut_iff hF).1,
      reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  obtain ⟨hF1, hc⟩ := eventually_defined_and_off_cut_of_undefinedOnBranchCutsOf pow_defined_half_complexAwayFromLogCut_iff (hF.mono fun _ h => h.1)
  rw [CalculusRule.awayFromBranchCuts, evalWithPowers_undefinedOnBranchCutsOf]
  have hsl : ∀ᶠ v in 𝓝 t, env "e" * v ∈ Complex.slitPlane := hc.mono fun v h => by
    have h := h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    simpa [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, CalculusRule.awayFromBranchCuts, evalWithPowers] using h
  exact rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (TrigAndExpLaws.complex_away_from_log_cut E)
    (LogDerivativeLaws.complex_away_from_log_cut E) (Section08_06.IncompleteGammaDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads])))
    (Section08_06.IncompleteGammaPowerLaws.complex_away_from_log_cut E) (pow_eq_exp_ln_mul_complexAwayFromLogCut E) hcs hF1
    (rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_eventually_d_mul_linear_in_log_ne_zero hF)
    (hsl.mono fun _ h => ⟨.inl h, .inl h, .inl h⟩)

/-- RUBI 8.6 #20 for an integer `b d n`, over ℂ off the branch cut of `ln(c x^n)`. -/
theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase.heads
    rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) (by simp [AllHeadsHaveMeaning, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase.heads,
      rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads, Heads.incompleteGamma])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E hE => ⟨rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_excluded_points_isolated (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E) (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase]),
      reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, env "b" * env "d" * env "n" = k := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] using hcs
      (.int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))) (by simp
          [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase])
  have hF1 := hF.mono fun _ h => h.1
  exact rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (TrigAndExpLaws.complex_away_from_log_cut E)
    (LogDerivativeLaws.complex_away_from_log_cut E) (Section08_06.IncompleteGammaDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase.heads,
        rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads])))
    (Section08_06.IncompleteGammaPowerLaws.complex_away_from_log_cut E) (pow_eq_exp_ln_mul_complexAwayFromLogCut E)
    (fun c h => hcs c (by simp only [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase,
        List.mem_cons] at h ⊢; tauto)) hF1
    (rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_eventually_d_mul_linear_in_log_ne_zero hF)
    ((rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined hF1).mono fun _ h => by
      have h0 := (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h
      rw [hk]
      exact ⟨.inr ⟨h0, k, rfl⟩, .inr ⟨h0, -k, by push_cast; rfl⟩,
        (InterpretationLaws.complex_away_from_log_cut E).pow.defined_of_eq_add_int (-k) h (by push_cast; rfl)⟩)

/-- RUBI 8.6 #21, in any interpretation with these laws. -/
theorem rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.conditions rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.body rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.result rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.integrals
        rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "p" = p, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  casesm* _ ∧ _
  have hb : e ≠ 0 := ‹_›
  have h1 := nhds_affine hb (Q := fun u => P.powDefined u n) ‹_›
  have h2 := nhds_affine hb (Q := fun u => I.lnDefined (c * P.pow u n)) ‹_›
  have h3 := nhds_affine hb (Q := fun u => f * (a + b * I.ln (c * P.pow u n)) ∈ DG p) ‹_›
  refine ⟨⟨⟨h1, h2⟩, h3⟩, fun Φ H1 => ⟨.inl hb, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul e⁻¹).congr_deriv ?_
  field_simp

/-- RUBI 8.6 #21, over ℝ. -/
theorem rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads])))⟩

/-- RUBI 8.6 #21, over ℂ. -/
theorem rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads])))⟩

/-- RUBI 8.6 #22, in any interpretation with these laws. -/
theorem rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.conditions rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.body rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.result rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.integrals
        rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "g" = g, env "h" = h, env "m" = m, env "p" = p, env "f" = f, env "a" = a, env "b" =
      b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  have hb : e ≠ 0 := ‹_›
  have h1 := nhds_affine hb (Q := fun u => P.powDefined u n) ‹_›
  have h2 := nhds_affine hb (Q := fun u => I.lnDefined (c * P.pow u n)) ‹_›
  have h3 := nhds_affine hb (Q := fun u => f * (a + b * I.ln (c * P.pow u n)) ∈ DG p) ‹_›
  have hd : d ≠ 0 := ‹_›
  have e1 : ∀ x, g + h * x = g * (d + e * x) * d⁻¹ := fun x => by
    field_simp
    linear_combination -x * ‹e * g + -(d * h) = 0›
  have h4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (g * x * d⁻¹) m :=
    nhds_affine hb (Q := fun u => P.powDefined (g * u * d⁻¹) m)
      ((‹∀ᶠ x in 𝓝 t, P.powDefined (g + h * x) m›).mono fun x h => e1 x ▸ h)
  refine ⟨⟨⟨.inl hd, h4⟩, ⟨h1, h2⟩, h3⟩, fun Φ H1 => ⟨.inl hb, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul e⁻¹).congr_deriv ?_
  rw [e1]
  field_simp

/-- RUBI 8.6 #22, over ℝ. -/
theorem rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads])))⟩

/-- RUBI 8.6 #22, over ℂ. -/
theorem rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads])))⟩

end

end OSR.Rubi
