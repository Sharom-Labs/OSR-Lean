module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.StatedRules014To042
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_06.Lemmas
import OSR.Rubi.Chapter08.Section08_09.LemmasProductLogPositivityAndOpenMap
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Product logarithm primitives on the incomplete gamma domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_real_gamma_productLog {t a c m p : ℝ} (hm : m + 1 ≠ 0) (ha : a ≠ 0)
    (h1 : 0 < t ∨ (t ≠ 0 ∧ ∃ k : ℤ, m = k))
    (hD : -Real.exp (-1) < a * t)
    (hc : 0 < c * Heads.realProductLog (a * t) ∨ (c * Heads.realProductLog (a * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -(m + 1) * Heads.realProductLog (a * t) ∈ realIncompleteGammaDomain (m + p + 1))
    (hpow : (PowerExtension.real).powDefined (-(m + 1) * Heads.realProductLog (a * t)) (m + p)) :
    HasDerivAt (fun v => v ^ m * realIncompleteGamma (m + p + 1) (-(m + 1) * Heads.realProductLog (a * v)) *
        (c * Heads.realProductLog (a * v)) ^ p * (a * (m + 1) * Real.exp (m * Heads.realProductLog (a * v)) *
          (-(m + 1) * Heads.realProductLog (a * v)) ^ (m + p))⁻¹)
      (t ^ m * (c * Heads.realProductLog (a * t)) ^ p * (1 + Heads.realProductLog (a * t))⁻¹) t := by
  have K := PowerDerivativeLaws.real
  have h0 := K.ne_zero _ _ hpow
  have hW := right_ne_zero_of_mul h0
  have h2 := (show 1 + Heads.realProductLog (a * t) ≠ 0 by linarith [Heads.neg_one_lt_realProductLog hD])
  have hE := Real.exp_ne_zero (Heads.realProductLog (a * t))
  have hzt := Heads.realProductLog_mul_exp hD
  have ht : t ≠ 0 := h1.elim ne_of_gt And.left
  have hw : HasDerivAt (fun v => Heads.realProductLog (a * v)) (Heads.realProductLog (a * t) / (t * (1 + Heads.realProductLog (a * t)))) t := by
    refine ((Heads.hasDerivAt_realProductLog hD).comp t
      ((hasDerivAt_id' t).const_mul a)).congr_deriv ?_
    field_simp
    linear_combination -hzt
  have d1 : HasDerivAt (fun v : ℝ => v ^ m) (m * t ^ m / t) t := K.hasDerivAt_pow_div h1
  have d2 : HasDerivAt (fun v => (c * Heads.realProductLog (a * v)) ^ p) _ t := K.hasDerivAt_comp_div hc (hw.const_mul c)
  have d3 : HasDerivAt (fun v => (-(m + 1) * Heads.realProductLog (a * v)) ^ (m + p)) _ t :=
    K.hasDerivAt_comp_div hpow (hw.const_mul (-(m + 1)))
  have d4 := (hasDerivAt_realIncompleteGamma (a := m + p + 1) hk).comp t
    (hw.const_mul (-(m + 1)))
  have d5 := (hw.const_mul m).exp
  have e4 : Real.exp (-(-(m + 1) * Heads.realProductLog (a * t))) =
      Real.exp (m * Heads.realProductLog (a * t)) * Real.exp (Heads.realProductLog (a * t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [add_sub_cancel_right, e4] at d4
  have hP : (-(m + 1) * Heads.realProductLog (a * t)) ^ (m + p) ≠ 0 := PowerAlgebraLaws.real.ne_zero _ _ hpow
  have hF := Real.exp_ne_zero (m * Heads.realProductLog (a * t))
  have hc0 : c * Heads.realProductLog (a * t) ≠ 0 := hc.elim ne_of_gt And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine (((d1.fun_mul d4).fun_mul d2).fun_mul (((d5.const_mul (a * (m + 1))).fun_mul
    d3).fun_inv (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hm) hF) hP))).congr_deriv ?_
  simp only [Function.comp, PowerExtension.real]
  generalize realIncompleteGamma (m + p + 1) _ = G
  generalize (-(m + 1) * Heads.realProductLog (a * t)) ^ (m + p) = Q at *
  generalize (c * Heads.realProductLog (a * t)) ^ p = R at *
  generalize t ^ m = T at *
  generalize Real.exp (m * Heads.realProductLog (a * t)) = F at *
  generalize Real.exp (Heads.realProductLog (a * t)) = X at *
  generalize Heads.realProductLog (a * t) = w at *
  have ha' : a = w * X / t := by field_simp; linear_combination -hzt
  subst ha'
  field_simp
  ring

private theorem realIncompleteGammaDomain_of_integer_or_pos {s z : ℝ} (hz : z ≠ 0)
    (h : (0 ≤ s ∧ ∃ k : ℤ, s = k) ∨ 0 < z) :
    z ∈ realIncompleteGammaDomain (s + 1) ∧ PowerExtension.real.powDefined z s := by
  rcases h with ⟨hs, k, rfl⟩ | hz'
  · have hk : 0 ≤ k := by exact_mod_cast hs
    refine ⟨.inr ⟨k.toNat, ?_⟩, .inr ⟨hz, k, rfl⟩⟩
    exact congrArg (fun n : ℤ => (n : ℝ) + 1) (Int.toNat_of_nonneg hk).symm
  · exact ⟨.inl hz', .inl hz'⟩

private theorem withHeadInterpretation_real_exp (E : HeadInterpretation ℝ) (z : ℝ) :
    (FieldInterpretation.real.withHeadInterpretation E).exp z = Real.exp z := rfl

private theorem domain_cases {A B C D E F : Prop}
    (h₁ : A ∨ C ∨ E) (h₂ : A ∨ C ∨ F) (h₃ : A ∨ D ∨ E) (h₄ : A ∨ D ∨ F)
    (h₅ : B ∨ C ∨ E) (h₆ : B ∨ C ∨ F) (h₇ : B ∨ D ∨ E) (h₈ : B ∨ D ∨ F) :
    (A ∧ B) ∨ (C ∧ D) ∨ (E ∧ F) := by
  classical
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    simp_all

/-- Keep the written divisors and allow the negative real gamma argument at positive integral order. -/
def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions : CalculusRule := { rubi08_09Rule032XPowerOverLinearInProductLogClosedForm with
  id := "integration.rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:32"
  conditions := [.ne (.var "m") (.int (-1)),
    .or (.ge (.var "m") (.int 0)) (.nint (.var "m")),
    .or (.ge (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))),
    .or (.int (.var "m")) (.nint (.var "m")),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))),
    .ne (.var "a") (.int 0)]
  offCutComplex := [] }

noncomputable def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

set_option maxHeartbeats 600000 in
theorem rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads, Heads.productLog, Heads.incompleteGamma], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads]))
  intro env hcs t hF
  simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithRealGammaConditions, rubi08_09Rule032XPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom, K.pow_neg_one] at hcs hF ⊢
  simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, ← le_iff_lt_or_eq] at hcs
  generalize env "a" = a, env "d" = d, env "m" = m at *
  have hm0 : m ≠ -1 := hcs.1
  have hdomain : (0 ≤ m ∧ ∃ k : ℤ, m = k) ∨ ((∀ k : ℤ, m ≠ k) ∧ a * (m + 1) < 0) := by
    obtain ⟨_, h₁, h₂, h₃, h₄, _⟩ := hcs
    rw [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]
    simpa using domain_cases (E := False) (F := False) (Or.imp_right Or.inl h₁)
      (Or.imp_right Or.inl h₁) (Or.imp_right Or.inl h₂) (Or.imp_right Or.inl h₂)
      (Or.imp_right Or.inl h₃) (Or.imp_right Or.inl h₃) (Or.imp_right Or.inl h₄) (Or.imp_right Or.inl h₄)
  have ha : a ≠ 0 := hcs.2.2.2.2.2
  have hm1 : m + 1 ≠ 0 := fun h => hm0 (by linarith)
  have hm := hF.1
  have hD : ∀ᶠ v in 𝓝 t, -Real.exp (-1) < a * v := hF.2.1
  have hden : ∀ᶠ v in 𝓝 t, d + d * Heads.realProductLog (a * v) ≠ 0 ∨
      (PowerExtension.realWithHeads E).powDefined (d + d * Heads.realProductLog (a * v)) (-1) := hF.2.2
  have hd : d ≠ 0 := by
    intro h
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])

  let c : ℝ := 1
  let p : ℝ := 0
  have hp : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (c * Heads.realProductLog (a * v)) p :=
    (hm.and hD).mono fun v ⟨hv, hD⟩ => by
      simpa [c, p] using K.int_defined (Heads.realProductLog (a * v)) 0
        (wc.ne_zero _ hD (mul_ne_zero ha (K.ne_zero _ _ hv)))

  let z (v : ℝ) := -(m + 1) * Heads.realProductLog (a * v)
  have hz : ∀ᶠ v in 𝓝 t, z v ∈ realIncompleteGammaDomain (m + p + 1) ∧
      (PowerExtension.realWithHeads E).powDefined (z v) (m + p) := by
    filter_upwards [hm, hD, hp] with v hv hDv hpv
    have hnz := wc.ne_zero _ hDv (mul_ne_zero ha (K.ne_zero _ _ hv))
    apply realIncompleteGammaDomain_of_integer_or_pos (mul_ne_zero (neg_ne_zero.2 hm1) hnz)
    rcases hdomain with h | h
    · exact .inl (by simpa [p] using h)

    · exact .inr (by simpa [z, neg_add_rev, add_comm] using Section08_09.neg_one_sub_mul_productLog_pos h.1 h.2 hv hDv)

  have hpow := hz.mono fun _ h => h.2
  have hGamma := hz.mono fun _ h => h.1
  have hden' : ∀ᶠ v in 𝓝 t, a * d * (m + 1) * Real.exp (m * Heads.realProductLog (a * v)) *
      (PowerExtension.realWithHeads E).pow (z v) (m + p) ≠ 0 := hpow.mono fun v hpv =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hd) hm1) (Real.exp_ne_zero _))
      ((PowerAlgebraLaws.real_with_heads E).ne_zero _ _ hpv)
  refine ⟨?_, ?_⟩
  · simp [z, c, p] at hGamma hpow hden'
    refine ⟨⟨hm, hD, hGamma⟩, ⟨hD, hpow⟩, ?_⟩
    exact (hden'.2.mono fun v hv => .inl ⟨⟨hden'.1, Real.exp_ne_zero _⟩, hv⟩)
  have H := (hasDerivAt_real_gamma_productLog (m := m) (p := p) (c := c) hm1 ha hm.self_of_nhds hD.self_of_nhds
    hp.self_of_nhds hGamma.self_of_nhds hpow.self_of_nhds).mul_const d⁻¹
  refine H.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * Heads.realProductLog (a * t) = d * (1 + Heads.realProductLog (a * t)) by ring, mul_inv]
    simp only [PowerExtension.realWithHeads, PowerExtension.real, c, p, one_mul, Real.rpow_zero, mul_one]
    ring
  · simp only [PowerExtension.realWithHeads, PowerExtension.real, mul_inv, neg_one_mul, withHeadInterpretation_real_exp, c, p, one_mul, Real.rpow_zero, mul_one, add_zero]
    rw [show -(m + 1) * Heads.realProductLog (a * v) =
      (-1 + -m) * Heads.realProductLog (a * v) by ring]
    ring

/-- Keep the written divisors and allow the negative real gamma argument at positive integral order. -/
def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions : CalculusRule := { rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm with
  id := "integration.rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:42"
  conditions := [.ne (.var "m") (.int (-1)),
    .or (.ge (.app2 .add (.var "m") (.var "p")) (.int 0)) (.or (.nint (.var "m")) (.nint (.var "p"))),
    .or (.ge (.app2 .add (.var "m") (.var "p")) (.int 0)) (.or (.nint (.var "m")) (.gt (.int 0) (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))))),
    .or (.ge (.app2 .add (.var "m") (.var "p")) (.int 0)) (.or (.gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))) (.nint (.var "p"))),
    .or (.ge (.app2 .add (.var "m") (.var "p")) (.int 0)) (.or (.gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))) (.gt (.int 0) (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))))),
    .or (.int (.app2 .add (.var "m") (.var "p"))) (.or (.nint (.var "m")) (.nint (.var "p"))),
    .or (.int (.app2 .add (.var "m") (.var "p"))) (.or (.nint (.var "m")) (.gt (.int 0) (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))))),
    .or (.int (.app2 .add (.var "m") (.var "p"))) (.or (.gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))) (.nint (.var "p"))),
    .or (.int (.app2 .add (.var "m") (.var "p"))) (.or (.gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))) (.gt (.int 0) (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1)))))]
  offCutComplex := [] }

noncomputable def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

set_option maxHeartbeats 600000 in
theorem rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads, Heads.productLog, Heads.incompleteGamma], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions.heads]))
  intro env hcs t hF
  simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithRealGammaConditions, rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom, K.pow_neg_one] at hcs hF ⊢
  simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, ← le_iff_lt_or_eq] at hcs
  generalize env "a" = a, env "d" = d, env "m" = m, env "c" = c, env "p" = p at *
  have hm0 : m ≠ -1 := hcs.1
  have hdomain : (0 ≤ m + p ∧ ∃ k : ℤ, m + p = k) ∨ (((∀ k : ℤ, m ≠ k) ∧ a * (m + 1) < 0) ∨ ((∀ k : ℤ, p ≠ k) ∧ c * (m + 1) < 0)) := by
    obtain ⟨_, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hcs
    rw [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]
    exact domain_cases h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hm1 : m + 1 ≠ 0 := fun h => hm0 (by linarith)
  have hm := hF.1.1
  have hD : ∀ᶠ v in 𝓝 t, -Real.exp (-1) < a * v := hF.1.2.1
  have hden : ∀ᶠ v in 𝓝 t, d + d * Heads.realProductLog (a * v) ≠ 0 ∨
      (PowerExtension.realWithHeads E).powDefined (d + d * Heads.realProductLog (a * v)) (-1) := hF.2.2
  have hd : d ≠ 0 := by
    intro h
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])

  have hp : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (c * Heads.realProductLog (a * v)) p := hF.1.2.2
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds
    (right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)))

  let z (v : ℝ) := -(m + 1) * Heads.realProductLog (a * v)
  have hz : ∀ᶠ v in 𝓝 t, z v ∈ realIncompleteGammaDomain (m + p + 1) ∧
      (PowerExtension.realWithHeads E).powDefined (z v) (m + p) := by
    filter_upwards [hm, hD, hp] with v hv hDv hpv
    have hnz := wc.ne_zero _ hDv (mul_ne_zero ha (K.ne_zero _ _ hv))
    apply realIncompleteGammaDomain_of_integer_or_pos (mul_ne_zero (neg_ne_zero.2 hm1) hnz)
    rcases hdomain with h | h
    · exact .inl (by simpa using h)

    · rcases h with ⟨hm, hA⟩ | ⟨hp, hC⟩
      · exact .inr (by simpa [z, neg_add_rev, add_comm] using Section08_09.neg_one_sub_mul_productLog_pos hm hA hv hDv)
      · have hpos : 0 < c * Heads.realProductLog (a * v) := hpv.resolve_right (fun h => h.2.elim hp)
        refine .inr ?_
        have hpos' : 0 < -(m + 1) * c := by nlinarith
        have hmul := mul_pos hpos' hpos
        exact pos_of_mul_pos_left (show 0 < -(m + 1) * Heads.realProductLog (a * v) * c ^ 2 by
          convert hmul using 1; ring) (sq_nonneg c)

  have hpow := hz.mono fun _ h => h.2
  have hGamma := hz.mono fun _ h => h.1
  have hden' : ∀ᶠ v in 𝓝 t, a * d * (m + 1) * Real.exp (m * Heads.realProductLog (a * v)) *
      (PowerExtension.realWithHeads E).pow (z v) (m + p) ≠ 0 := hpow.mono fun v hpv =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hd) hm1) (Real.exp_ne_zero _))
      ((PowerAlgebraLaws.real_with_heads E).ne_zero _ _ hpv)
  refine ⟨?_, ?_⟩
  · dsimp [z] at hGamma hpow hden'
    simp only [neg_add_rev] at hGamma hpow hden'
    refine ⟨⟨⟨hm, hD, hGamma⟩, hD, hp⟩, ⟨hD, hpow⟩, ?_⟩
    exact hpow.mono fun _ hv => .inl ⟨⟨⟨⟨ha, hd⟩, hm1⟩, Real.exp_ne_zero _⟩,
      (PowerAlgebraLaws.real_with_heads E).ne_zero _ _ hv⟩
  have H := (hasDerivAt_real_gamma_productLog (m := m) (p := p) (c := c) hm1 ha hm.self_of_nhds hD.self_of_nhds
    hp.self_of_nhds hGamma.self_of_nhds hpow.self_of_nhds).mul_const d⁻¹
  refine H.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * Heads.realProductLog (a * t) = d * (1 + Heads.realProductLog (a * t)) by ring, mul_inv]
    simp only [PowerExtension.realWithHeads, PowerExtension.real]
    ring
  · simp only [PowerExtension.realWithHeads, PowerExtension.real, mul_inv, neg_one_mul, withHeadInterpretation_real_exp]
    rw [show -(m + 1) * Heads.realProductLog (a * v) =
      (-1 + -m) * Heads.realProductLog (a * v) by ring]
    ring

private theorem hasDerivAt_real_gamma_productLog_linear {t a b c p : ℝ} (hb : b ≠ 0)
    (hD : -Real.exp (-1) < a + b * t)
    (hc : 0 < c * Heads.realProductLog (a + b * t) ∨ (c * Heads.realProductLog (a + b * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -Heads.realProductLog (a + b * t) ∈ realIncompleteGammaDomain (p + 1))
    (hpow : PowerExtension.real.powDefined (-Heads.realProductLog (a + b * t)) p) :
    HasDerivAt (fun v => realIncompleteGamma (p + 1) (-Heads.realProductLog (a + b * v)) *
        (c * Heads.realProductLog (a + b * v)) ^ p * (b * (-Heads.realProductLog (a + b * v)) ^ p)⁻¹)
      ((c * Heads.realProductLog (a + b * t)) ^ p * (1 + Heads.realProductLog (a + b * t))⁻¹) t := by
  have K := PowerDerivativeLaws.real
  have h0 := K.ne_zero _ _ hpow
  have hW := neg_ne_zero.1 h0
  have h2 := (show 1 + Heads.realProductLog (a + b * t) ≠ 0 by linarith [Heads.neg_one_lt_realProductLog hD])
  have hE := Real.exp_ne_zero (Heads.realProductLog (a + b * t))
  have hw : HasDerivAt (fun v => Heads.realProductLog (a + b * v))
      (b / (Real.exp (Heads.realProductLog (a + b * t)) * (1 + Heads.realProductLog (a + b * t)))) t := by
    refine ((Heads.hasDerivAt_realProductLog hD).comp t
      (((hasDerivAt_id' t).const_mul b).const_add a)).congr_deriv ?_
    field_simp
  have d2 : HasDerivAt (fun v => (c * Heads.realProductLog (a + b * v)) ^ p) _ t := K.hasDerivAt_comp_div hc (hw.const_mul c)
  have d3 : HasDerivAt (fun v => (-Heads.realProductLog (a + b * v)) ^ p) _ t := K.hasDerivAt_comp_div hpow hw.fun_neg
  have d4 := (hasDerivAt_realIncompleteGamma hk).comp t hw.fun_neg
  rw [add_sub_cancel_right, neg_neg] at d4
  have hP : (-Heads.realProductLog (a + b * t)) ^ p ≠ 0 := PowerAlgebraLaws.real.ne_zero _ _ hpow
  have hc0 : c * Heads.realProductLog (a + b * t) ≠ 0 := hc.elim ne_of_gt And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine ((d4.fun_mul d2).fun_mul ((d3.const_mul b).fun_inv (mul_ne_zero hb hP))).congr_deriv ?_
  simp only [Function.comp, PowerExtension.real]
  generalize realIncompleteGamma (p + 1) _ = G
  generalize (-Heads.realProductLog (a + b * t)) ^ p = Q at *
  generalize (c * Heads.realProductLog (a + b * t)) ^ p = R at *
  generalize Real.exp (Heads.realProductLog (a + b * t)) = X at *
  generalize Heads.realProductLog (a + b * t) = w at *
  field_simp
  ring

/-- The real gamma argument may be negative when the exponent in its integrand is a natural number. -/
def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions : CalculusRule := { rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm with
  id := "integration.rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:18"
  conditions := [.ne (.var "b") (.int 0),
    .or (.ge (.var "p") (.int 0)) (.nint (.var "p")),
    .or (.ge (.var "p") (.int 0)) (.gt (.int 0) (.var "c")),
    .or (.int (.var "p")) (.nint (.var "p")),
    .or (.int (.var "p")) (.gt (.int 0) (.var "c"))]
  offCutComplex := [] }

noncomputable def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

theorem rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions.heads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions.heads, Heads.productLog, Heads.incompleteGamma], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions.heads]))
  intro env hcs t hF
  simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithRealGammaConditions, rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom, K.pow_neg_one] at hcs hF ⊢
  simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] at hcs
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d at *
  obtain ⟨hb, h₁, h₂, h₃, h₄⟩ := hcs
  have hdomain : (0 ≤ p ∧ ∃ k : ℤ, p = k) ∨ ((∀ k : ℤ, p ≠ k) ∧ c < 0) := by
    rw [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]
    simpa using domain_cases (E := False) (F := False) (Or.imp_right Or.inl h₁)
      (Or.imp_right Or.inl h₁) (Or.imp_right Or.inl h₂) (Or.imp_right Or.inl h₂)
      (Or.imp_right Or.inl h₃) (Or.imp_right Or.inl h₃) (Or.imp_right Or.inl h₄) (Or.imp_right Or.inl h₄)
  have hD : ∀ᶠ v in 𝓝 t, -Real.exp (-1) < a + b * v := hF.1.1
  have hp : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (c * Heads.realProductLog (a + b * v)) p := hF.1.2
  have hden : ∀ᶠ v in 𝓝 t, d + d * Heads.realProductLog (a + b * v) ≠ 0 ∨
      (PowerExtension.realWithHeads E).powDefined (d + d * Heads.realProductLog (a + b * v)) (-1) := hF.2.2
  have hd : d ≠ 0 := by
    intro h
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])
  have hz : ∀ᶠ v in 𝓝 t, -Heads.realProductLog (a + b * v) ∈ realIncompleteGammaDomain (p + 1) ∧
      (PowerExtension.realWithHeads E).powDefined (-Heads.realProductLog (a + b * v)) p := by
    filter_upwards [hp] with v hv
    apply realIncompleteGammaDomain_of_integer_or_pos (neg_ne_zero.2 (right_ne_zero_of_mul (K.ne_zero _ _ hv)))
    rcases hdomain with h | ⟨hn, hc⟩
    · exact .inl h
    · exact .inr (neg_pos.mpr (neg_of_mul_pos_right (hv.resolve_right fun hh => hh.2.elim hn) hc.le))
  have hGamma := hz.mono fun _ h => h.1
  have hpow := hz.mono fun _ h => h.2
  have hInv : ∀ᶠ v in 𝓝 t, ((¬b = 0 ∧ ¬d = 0) ∧
      (PowerExtension.realWithHeads E).pow (-Heads.realProductLog (a + b * v)) p ≠ 0) ∨
      (PowerExtension.realWithHeads E).powDefined
        (b * d * (PowerExtension.realWithHeads E).pow (-Heads.realProductLog (a + b * v)) p) (-1) :=
    hpow.mono fun _ hv => .inl ⟨⟨hb, hd⟩, (PowerAlgebraLaws.real_with_heads E).ne_zero _ _ hv⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((hasDerivAt_real_gamma_productLog_linear hb hD.self_of_nhds hp.self_of_nhds
    hGamma.self_of_nhds hpow.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * Heads.realProductLog (a + b * t) = d * (1 + Heads.realProductLog (a + b * t)) by ring, mul_inv]
    simp only [PowerExtension.realWithHeads, PowerExtension.real]
    ring
  · simp only [PowerExtension.realWithHeads, PowerExtension.real, mul_inv]
    ring

end OSR.Rubi
