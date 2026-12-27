module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_06.LemmasGammaAndIncompleteGammaPowers
public import OSR.Rubi.Chapter08.Section08_06.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # The incomplete gamma closed form with both written orders in domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

private theorem real_compatible {E : HeadInterpretation ℝ} (m n r z : ℝ)
    (hr : (∀ k : ℤ, n ≠ k) ∨ n < 0 ∨ 0 = n ∨ ((∃ k : ℤ, m = k) ∧ 0 < m + n + 1) ∨
      ((∀ k : ℤ, m ≠ k) ∧ 0 < r))
    (hr0 : r ≠ 0) (hp : (PowerExtension.realWithHeads E).powDefined z m)
    (h : r * z ∈ realIncompleteGammaDomain n) :
    (PowerExtension.realWithHeads E).powDefined (r * z) m ∧ r * z ∈ realIncompleteGammaDomain (m + n + 1) := by
  rcases h with h | ⟨k, rfl⟩
  · exact ⟨.inl h, .inl h⟩
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases hr with hn | hn | hn | ⟨⟨j, rfl⟩, hj⟩ | ⟨hm, hr⟩
  · exact (hn (k + 1) (by push_cast; ring)).elim
  · linarith
  · linarith
  · have hrz : r * z ≠ 0 := mul_ne_zero hr0 ((PowerDerivativeLaws.realWithHeads E).ne_zero _ _ hp)
    have hj' : 0 ≤ j + (k : ℤ) + 1 := by
      have h₁ : (0 : ℝ) < ((j + (k : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
      have h₂ : (0 : ℤ) < j + (k : ℤ) + 2 := by exact_mod_cast h₁
      omega
    refine ⟨.inr ⟨hrz, j, rfl⟩, .inr ⟨(j + (k : ℤ) + 1).toNat, ?_⟩⟩
    have H : ((((j + (k : ℤ) + 1).toNat : ℕ) : ℤ) : ℝ) = ((j + (k : ℤ) + 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hj']
    push_cast at H
    linear_combination -H
  · have h := mul_pos hr (hp.resolve_right fun h => h.2.elim hm)
    exact ⟨.inl h, .inl h⟩

private theorem complex_compatible {E : HeadInterpretation ℂ} (m n r z : ℂ)
    (hr : (∀ k : ℤ, n ≠ k) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt n 0 ∨ 0 = n ∨
      ((∃ k : ℤ, m = k) ∧ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (m + n + 1)) ∨
      ((∀ k : ℤ, m ≠ k) ∧ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 r))
    (hr0 : r ≠ 0) (hp : (PowerExtension.complexWithHeads E).powDefined z m)
    (h : r * z ∈ incompleteGammaDomain n) :
    (PowerExtension.complexWithHeads E).powDefined (r * z) m ∧ r * z ∈ incompleteGammaDomain (m + n + 1) := by
  rcases h with h | ⟨k, rfl⟩
  · exact ⟨.inl h, .inl h⟩
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases hr with hn | hn | hn | ⟨⟨j, rfl⟩, hj⟩ | ⟨hm, hr⟩
  · exact (hn (k + 1) (by push_cast; ring)).elim
  · have h := hn.2.2
    simp at h
    linarith
  · have h := congrArg Complex.re hn
    simp at h
    linarith
  · have hrz : r * z ≠ 0 := mul_ne_zero hr0 ((PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hp)
    have hj' : 0 ≤ j + (k : ℤ) + 1 := by
      have h₁ := hj.2.2
      simp at h₁
      have h₂ : (0 : ℝ) < ((j + (k : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
      have h₃ : (0 : ℤ) < j + (k : ℤ) + 2 := by exact_mod_cast h₂
      omega
    refine ⟨.inr ⟨hrz, j, rfl⟩, .inr ⟨(j + (k : ℤ) + 1).toNat, ?_⟩⟩
    have H : ((((j + (k : ℤ) + 1).toNat : ℕ) : ℤ) : ℂ) = ((j + (k : ℤ) + 1 : ℤ) : ℂ) := by
      rw [Int.toNat_of_nonneg hj']
    push_cast at H
    linear_combination -H
  · have hz := hp.resolve_right fun h => h.2.elim hm
    have hr₀ : (0 : ℝ) < r.re := by simpa using hr.2.2
    have hg : ((r.re : ℝ) : ℂ) * z = r * z := by congr 1; exact Complex.ext rfl (by simpa using hr.2.1.symm)
    have h : r * z ∈ Complex.slitPlane := by
      rw [← hg, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact hz.imp (mul_pos hr₀) (mul_ne_zero hr₀.ne')
    exact ⟨.inl h, .inl h⟩

/-- Keep the written divisors and ensure that both orders have a value. -/
def rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions : CalculusRule := { rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm with
  id := "integration.rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions"
  conditions := [.ne (.var "m") (.int (-1)), .ne (.var "b") (.int 0),
    .or (.nint (.var "n")) (.or (.ge (.int 0) (.var "n"))
      (.or (.int (.var "m")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)))),
    .or (.nint (.var "n")) (.or (.ge (.int 0) (.var "n"))
      (.or (.gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (.nint (.var "m"))))] }

/-- The incomplete gamma head with its registered meaning. -/
noncomputable def rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.heads : List HeadSemantics := rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads

/-- RUBI 8.6 #6 with compatible order domains, in any interpretation with these laws. -/
theorem rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (gc :
    Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (compatible : ∀ (m n r z : 𝕜),
      ((∀ k : ℤ, n ≠ k) ∨ I.lt n 0 ∨ 0 = n ∨
        ((∃ k : ℤ, m = k) ∧ I.lt 0 (m + n + 1)) ∨ ((∀ k : ℤ, m ≠ k) ∧ I.lt 0 r)) →
      r ≠ 0 → P.powDefined z m → r * z ∈ DG n → P.powDefined (r * z) m ∧ r * z ∈ DG (m + n + 1)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.conditions rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.body
        rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.result := by
  intro env hcs t hF
  simp [rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions, rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hG : ∀ᶠ x in 𝓝 t, b * x ∈ DG n := ‹_›
  have hd : d ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hr : (∀ k : ℤ, n ≠ k) ∨ I.lt n 0 ∨ 0 = n ∨
      ((∃ k : ℤ, m = k) ∧ I.lt 0 (m + n + 1)) ∨ ((∀ k : ℤ, m ≠ k) ∧ I.lt 0 (b * d⁻¹)) := by
    by_cases hn : ∃ k : ℤ, n = k
    · right
      by_cases hlt : I.lt n 0
      · exact .inl hlt
      right
      by_cases h0 : 0 = n
      · exact .inl h0
      right
      have take : ∀ {A : Prop}, ((∀ k : ℤ, n ≠ k) ∨ (I.lt n 0 ∨ 0 = n) ∨ A) → A :=
        fun h => ((h.resolve_left (fun h' => hn.elim h')).resolve_left (fun h' => h'.elim hlt h0))
      by_cases hm : ∃ k : ℤ, m = k
      · have h := take (A := I.lt 0 (m + n + 1) ∨ (∀ k : ℤ, m ≠ k)) ‹_›
        exact .inl ⟨hm, h.resolve_right (fun h' => hm.elim h')⟩
      · have h := take (A := (∃ k : ℤ, m = k) ∨ ((d ≠ 0 ∨ P.powDefined d (-1)) ∧ I.lt 0 (b * d⁻¹))) ‹_›
        exact .inr ⟨fun k h' => hm ⟨k, h'⟩, (h.resolve_left hm).2⟩
    · exact .inl fun k h => hn ⟨k, h⟩
  have hA : ∀ᶠ x in 𝓝 t, P.powDefined (b * x) m ∧ b * x ∈ DG (m + n + 1) := (hp.and hG).mono fun x h => by
    have hEq : b * d⁻¹ * (d * x) = b * x := by field_simp
    have h' := compatible m n (b * d⁻¹) (d * x) hr (mul_ne_zero hb (inv_ne_zero hd)) h.1 (hEq ▸ h.2)
    exact hEq ▸ h'
  have h1 := hA.mono fun _ h => h.2
  have h2 := hA.mono fun _ h => h.1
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
  have hn := (gp.deriv _ _ hG.self_of_nhds hz).1
  have hn' : P.powDefined (b * t) n := K.defined_of_eq_add_int 1 hn (by simp)
  have hq2 : P.pow (b * t) (m + n) = P.pow (b * t) m * (P.pow (b * t) (n + -1) * (b * t)) := by
    rw [(A.add _ m n h2.self_of_nhds hn').2,
      K.pow_eq_pow_mul_zpow (p := n + -1) (q := n) 1 hz (by push_cast; ring), zpow_one]
  refine (((H3.fun_mul H1).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add (((H4.fun_mul H2).fun_mul
    ((H5.fun_inv hz0).mul_const ((m + 1)⁻¹ * b⁻¹))).fun_neg)).congr_deriv ?_
  simp only [Function.comp, add_sub_cancel_right, add_neg_cancel_right, hq, hq2]
  generalize P.pow (b * t) m = v1 at *
  generalize P.pow (d * t) m = v2 at *
  field_simp
  ring

/-- RUBI 8.6 #6 with compatible order domains, over ℝ. -/
theorem rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.heads
    rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.heads, rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.heads, rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) real_compatible⟩

/-- RUBI 8.6 #6 with compatible order domains, over ℂ. -/
theorem rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.heads
    rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.heads, rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormWithOrderDomainConditions.heads,
          rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E) complex_compatible⟩

end OSR.Rubi
