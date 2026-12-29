module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.Lemmas
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # The two-order closed form for the exponential integral -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ei Li : 𝕜 → 𝕜} {DE DL : Set 𝕜} {Eₙ : 𝕜 → 𝕜 → 𝕜} {DEₙ : 𝕜 → Set 𝕜}

private theorem complex_step {s z : ℂ} (hz : z ∈ Heads.expIntegralEDomain (s + 1)) :
    z * Heads.complexExpIntegralE s z = Complex.exp (-z) - s * Heads.complexExpIntegralE (s + 1) z := by
  have hz0 := Heads.expIntegralEDomain_ne_zero hz
  have hg := Heads.one_sub_mem_slit_gamma_domain_of_mem_expIntegralEDomain hz
  rw [show 1 - (s + 1) = -s by ring] at hg
  have h := complexIncompleteGamma_add_one hg
  rw [Heads.complexExpIntegralE, Heads.complexExpIntegralE, show 1 - s = -s + 1 by ring, h,
    show 1 - (s + 1) = -s by ring, add_sub_cancel_right, Complex.cpow_sub _ _ hz0,
    Complex.cpow_neg, Complex.cpow_one]
  have h₀ : z ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hz0]
  field_simp
  ring

private theorem real_step {s z : ℝ} (hz : z ∈ Heads.realExpIntegralEDomain (s + 1)) :
    z * Heads.realExpIntegralE s z = Real.exp (-z) - s * Heads.realExpIntegralE (s + 1) z := by
  have h : (z : ℂ) ∈ Heads.expIntegralEDomain ((s : ℂ) + 1) := by
    rcases hz with hz | ⟨hz, k, hk⟩
    · exact Or.inl (by simpa using hz)
    · exact Or.inr ⟨by exact_mod_cast hz, k, by exact_mod_cast hk⟩
  have hs : z ∈ Heads.realExpIntegralEDomain s := by simpa using Heads.realExpIntegralEDomain_sub_one hz
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_exp,
    ← Heads.complexExpIntegralE_ofReal hs, ← Heads.complexExpIntegralE_ofReal hz, Complex.ofReal_add,
    Complex.ofReal_one] using complex_step h

private theorem real_compatible {E : HeadInterpretation ℝ} (m n r z : ℝ)
    (hr : 0 < n ∨ (∀ k : ℤ, n ≠ k) ∨ ((∃ k : ℤ, m = k) ∧ (0 < m ∨ m = 0)) ∨
      ((∀ k : ℤ, m ≠ k) ∧ 0 < r))
    (hp : (PowerExtension.realWithHeads E).powDefined z m)
    (h : r * z ∈ Heads.realExpIntegralEDomain n) : r * z ∈ Heads.realExpIntegralEDomain (-m) := by
  rcases h with h | ⟨h0, k, hk⟩
  · exact .inl h
  rcases hr with hn | hn | ⟨⟨j, rfl⟩, hj⟩ | ⟨hm, hr⟩
  · have hkn : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  · exact (hn (-k) (by push_cast; exact hk)).elim
  · have hj' : (0 : ℤ) ≤ j := by exact_mod_cast (hj.elim le_of_lt (fun h => h.symm.le))
    exact .inr ⟨h0, j.toNat, by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj']⟩
  · exact .inl (mul_pos hr (hp.resolve_right fun h => h.2.elim hm))

private theorem complex_compatible {E : HeadInterpretation ℂ} (m n r z : ℂ)
    (hr : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 n ∨ (∀ k : ℤ, n ≠ k) ∨
      ((∃ k : ℤ, m = k) ∧ ((FieldInterpretation.complex.withHeadInterpretation E).lt 0 m ∨ m = 0)) ∨
      ((∀ k : ℤ, m ≠ k) ∧ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 r))
    (hp : (PowerExtension.complexWithHeads E).powDefined z m)
    (h : r * z ∈ Heads.expIntegralEDomain n) : r * z ∈ Heads.expIntegralEDomain (-m) := by
  rcases h with h | ⟨h0, k, hk⟩
  · exact .inl h
  rcases hr with hn | hn | ⟨⟨j, rfl⟩, hj⟩ | ⟨hm, hr⟩
  · have hn' := hn.2.2
    have hk' := congrArg Complex.re hk
    have hkn : (0 : ℝ) ≤ k := k.cast_nonneg
    simp at hn' hk'
    linarith
  · exact (hn (-k) (by push_cast; exact hk)).elim
  · have hj' : (0 : ℤ) ≤ j := by
      rcases hj with hj | hj
      · exact_mod_cast (show (0 : ℝ) ≤ j by simpa using (le_of_lt hj.2.2))
      · exact_mod_cast (show (0 : ℝ) ≤ j by have := congrArg Complex.re hj; simp_all)
    exact .inr ⟨h0, j.toNat, by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj']⟩
  · have hz := hp.resolve_right fun h => h.2.elim hm
    have hr₀ : (0 : ℝ) < r.re := by simpa using hr.2.2
    have hg : ((r.re : ℝ) : ℂ) * z = r * z := by congr 1; exact Complex.ext rfl (by simpa using hr.2.1.symm)
    apply Or.inl
    rw [← hg, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact hz.imp (mul_pos hr₀) (mul_ne_zero hr₀.ne')

/-- The printed closed form, requiring the denominator and a domain for both orders. -/
def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions : CalculusRule := { rubi08_03Rule006XPowerTimesExpIntegralEClosedForm with
  id := "integration.rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions"
  conditions := [.ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .or (.gt (.var "n") (.int 0)) (.or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)))),
    .or (.gt (.var "n") (.int 0)) (.or (.nint (.var "n")) (.or (.ge (.var "m") (.int 0)) (.nint (.var "m"))))] }

/-- The exponential integral with its registered meaning. -/
noncomputable def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.heads : List HeadSemantics := rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads

/-- RUBI 8.3 #6 with compatible order domains, in any interpretation with these laws. -/
theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ec : Section08_03.ExponentialIntegralEDerivativeLaws I Eₙ
    DEₙ) (step : ∀ s z, z ∈ DEₙ (s + 1) → z * Eₙ s z = I.exp (-z) - s * Eₙ (s + 1) z)
    (compatible : ∀ (m n r z : 𝕜),
      (I.lt 0 n ∨ (∀ k : ℤ, n ≠ k) ∨ ((∃ k : ℤ, m = k) ∧ (I.lt 0 m ∨ m = 0)) ∨
        ((∀ k : ℤ, m ≠ k) ∧ I.lt 0 r)) →
      P.powDefined z m → r * z ∈ DEₙ n → r * z ∈ DEₙ (-m)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.conditions rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.body
        rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.result := by
  intro env hcs t hF
  simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head,
    ec.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "b" = b at *
  casesm* _ ∧ _
  have hmn : m + n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, b * x ∈ DEₙ n := ‹_›
  have hd : d ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hb : b ≠ 0 := left_ne_zero_of_mul (ec.ne_zero _ _ hE.self_of_nhds)
  have hr : I.lt 0 n ∨ (∀ k : ℤ, n ≠ k) ∨ ((∃ k : ℤ, m = k) ∧ (I.lt 0 m ∨ m = 0)) ∨
      ((∀ k : ℤ, m ≠ k) ∧ I.lt 0 (b * d⁻¹)) := by
    by_cases hn : I.lt 0 n
    · exact .inl hn
    by_cases hn' : ∃ k : ℤ, n = k
    · right; right
      have choose : ∀ {A : Prop}, (I.lt 0 n ∨ (∀ k : ℤ, n ≠ k) ∨ A) → A :=
        fun h => (h.resolve_left hn).resolve_left (fun h => hn'.elim h)
      by_cases hm : ∃ k : ℤ, m = k
      · exact .inl ⟨hm, (choose (A := (I.lt 0 m ∨ m = 0) ∨ (∀ k : ℤ, m ≠ k)) ‹_›).resolve_right (fun h => hm.elim h)⟩
      · have h := choose (A := (∃ k : ℤ, m = k) ∨ ((d ≠ 0 ∨ P.powDefined d (-1)) ∧ I.lt 0 (b * d⁻¹))) ‹_›
        exact .inr ⟨fun k h => hm ⟨k, h⟩, (h.resolve_left hm).2⟩
    · exact .inr (.inl fun k h => hn' ⟨k, h⟩)
  have h1 : ∀ᶠ x in 𝓝 t, b * x ∈ DEₙ (-m) := (hp.and hE).mono fun x h => by
    have hEq : b * d⁻¹ * (d * x) = b * x := by field_simp
    have hd' := compatible m n (b * d⁻¹) (d * x) hr h.1 (hEq ▸ h.2)
    exact hEq ▸ hd'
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
  have h3 := step (n + -1) (b * t) (by simpa using hE.self_of_nhds)
  have h4 := step (-m + -1) (b * t) (by simpa using h1.self_of_nhds)
  rw [neg_add_cancel_right, mul_comm b t] at h3 h4
  simp only [Function.comp, hq, add_sub_cancel_right]
  field_simp
  linear_combination P.pow (d * t) m * (h4 - h3)

/-- RUBI 8.3 #6 with compatible order domains, over ℝ. -/
theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.heads
    rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads])))
      (fun _ _ h => real_step h) real_compatible⟩

/-- RUBI 8.3 #6 with compatible order domains, over ℂ. -/
theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.heads
    rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads, Heads.expIntegralE],
    fun E hE => rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_03.ExponentialIntegralEDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormWithOrderDomainConditions.heads, rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads])))
      (fun _ _ h => complex_step h) complex_compatible⟩

/-- For `m = -1`, use the real `Ei` representation of the second primitive, on both signs of `b*x`. -/
def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight : CalculusRule :=
  { rubi08_03Rule006XPowerTimesExpIntegralEClosedForm with
    id := "integration.rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight"
    conditions := [.eq (.var "m") (.int (-1)), .ne (.var "n") (.int 1)]
    result := .app2 .mul
      (.app2 .add (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [.var "n", .app2 .mul (.var "b") (.var "x")]))
        (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [.app1 .neg (.app2 .mul (.var "b") (.var "x"))])))
      (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int (-1)))) (.int (-1))) }

noncomputable def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight.heads : List HeadSemantics :=
  [Heads.expIntegralE, Heads.expIntegralEi]

theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight_holds_real :
    rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight.HoldsForAllExponentsWithHeads
      rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning,
    rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight.heads, Heads.expIntegralE, Heads.expIntegralEi], ?_⟩
  intro E hE
  let K := PowerDerivativeLaws.realWithHeads E
  let e := Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight.heads]))
  let ei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real (hE.of_single_head (by simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight.heads]))
  intro env hc t hF
  simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormAtReciprocalWeight,
    rubi08_03Rule006XPowerTimesExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one,
    e.head, e.dom, ei.head, ei.dom] at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "d" = d, env "b" = b at *
  obtain ⟨rfl, hn⟩ := hc
  have hd : d ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hF.1.self_of_nhds)
  have hz := (hF.2.mono fun _ hv => e.ne_zero _ _ hv)
  have hzt := hz.self_of_nhds
  have ht := right_ne_zero_of_mul hzt
  have hf : HasDerivAt (fun v : ℝ => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  have h₁ := (e.deriv _ _ hF.2.self_of_nhds).comp t hf
  have h₂ := (Heads.hasDerivAt_realExpIntegralEi (neg_ne_zero.mpr hzt)).comp t hf.neg
  have hn0 : n + -1 ≠ 0 := by intro h; exact hn (by linarith)
  refine ⟨⟨⟨hF.2, left_ne_zero_of_mul hzt, hz.mono (fun _ hv => right_ne_zero_of_mul hv)⟩,
    .inl ⟨hd, hn0⟩⟩, ?_⟩
  have hr := real_step (s := n - 1) (z := b * t) (by simpa using hF.2.self_of_nhds)
  rw [sub_add_cancel] at hr
  rw [← mul_inv_rev, K.pow_neg_one]

  refine ((h₁.fun_add h₂).mul_const ((d * (n + -1))⁻¹)).congr_deriv ?_
  simp only [← sub_eq_add_neg, div_eq_mul_inv]
  field_simp [left_ne_zero_of_mul hzt, ht, hd, sub_ne_zero.mpr hn]
  linear_combination -hr

/-- The two-order formula wherever its common complex argument is off the negative axis. -/
def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut : CalculusRule :=
  { rubi08_03Rule006XPowerTimesExpIntegralEClosedForm with
    id := "integration.rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut"
    conditions := [.ne (.app2 .add (.var "m") (.var "n")) (.int 0), .ne (.var "b") (.int 0)]
    offCutComplex := [.app2 .mul (.var "b") (.var "x")] }

noncomputable def rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut.heads : List HeadSemantics :=
  rubi08_03Rule006XPowerTimesExpIntegralEClosedForm.heads

theorem rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut_holds_complex :
    rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut.HoldsForAllExponentsWithHeads
      rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_03.expIntegralE_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  let ec := Section08_03.ExponentialIntegralEDerivativeLaws.complex hE
  refine ⟨?_, antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane
    fun env hcs t hF => ?_⟩
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
    simp only [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut, List.mem_singleton] at he
    subst e
    have hb : env "b" ≠ 0 := by simpa [ConditionHolds, TermIsDefined, exprValue] using hc.2.1
    exact ⟨.of_forall fun _ => by trivial, ((HasNonzeroDerivativeNear.var t).const_mul hb).congr fun v => by
      simp [exprValue]⟩
  simp [rubi08_03Rule006XPowerTimesExpIntegralEClosedFormOffArgumentCut,
    rubi08_03Rule006XPowerTimesExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom, K.pow_neg_one,
    CalculusRule.awayFromBranchCuts] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "b" = b at *
  obtain ⟨hmn, hb⟩ := hcs
  obtain ⟨⟨hp, hE⟩, hslit⟩ := hF
  have h1 : ∀ᶠ v in 𝓝 t, b * v ∈ Heads.expIntegralEDomain (-m) := hslit.mono fun _ h => .inl h
  have h2 := eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl : m + 1 = m + (1 : ℤ))
  have hd := left_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  refine ⟨by from_hyps, ?_⟩
  have hl : ∀ c : ℂ, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id' t).const_mul c
  have H1 := (ec.deriv _ _ hE.self_of_nhds).comp t (hl b)
  have H2 := (ec.deriv _ _ h1.self_of_nhds).comp t (hl b)
  have H3 := K.hasDerivAt_comp (f := fun v => d * v) h2.self_of_nhds (hl d)
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hq : (PowerExtension.complexWithHeads E).pow (d * t) (m + 1) =
      (PowerExtension.complexWithHeads E).pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  refine (((H3.fun_mul H1).mul_const ((m + n)⁻¹ * d⁻¹)).fun_add
    (((H3.fun_mul H2).mul_const ((m + n)⁻¹ * d⁻¹)).fun_neg)).congr_deriv ?_
  have h3 := complex_step (s := n + -1) (z := b * t) (by simpa using hE.self_of_nhds)
  have h4 := complex_step (s := -m + -1) (z := b * t) (by simpa using h1.self_of_nhds)
  rw [neg_add_cancel_right, mul_comm b t] at h3 h4
  simp only [Function.comp, hq, add_sub_cancel_right]
  field_simp
  linear_combination (PowerExtension.complexWithHeads E).pow (d * t) m * (h4 - h3)

end

end OSR.Rubi
