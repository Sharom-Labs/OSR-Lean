module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRules004To007
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_06.Lemmas
import OSR.Toolkit.ExponentialBase
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! Real shifted-power gamma antiderivatives, including positive integral orders. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the written divisors, the integer shift, and the real incomplete gamma domain. -/
def rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain : CalculusRule := { rubi02_01Rule007LinearPowerTimesExpClosedForm with
  id := "integration.rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain"
  conditions :=
    [.or (.int (.var "m")) (.gt (.int 0)
      (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app1 .ln (.var "F")))
        (.pow (.var "d") (.int (-1))))),
     .or (.ge (.var "m") (.int 0)) (.nint (.var "m"))] ++ rubi02_01Rule007LinearPowerTimesExpClosedForm.conditions
  offCutComplex := [] }

noncomputable def rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain.heads : List HeadSemantics := rubi02_01Rule007LinearPowerTimesExpClosedForm.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜} {Off : 𝕜 → Prop}

private theorem rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain_local (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_01Rule007LinearPowerTimesExpClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hOff : ∀ z, Off z → (P.powDefined z (env "m" + 1) ∧ z ∈ DG (env "m" + 1)) ∧
      ∀ k : ℤ, P.powDefined z (env "m" + -(k : 𝕜)))
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_01Rule007LinearPowerTimesExpClosedForm.body ∧
      ∀ e ∈ rubi02_01Rule007LinearPowerTimesExpClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_01Rule007LinearPowerTimesExpClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_01Rule007LinearPowerTimesExpClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_01Rule007LinearPowerTimesExpClosedForm.body) t := by
  simp [rubi02_01Rule007LinearPowerTimesExpClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, I.toInt?_eq,
    K.pow_neg_one, -eventually_and] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g, env "e" = e, env "f" =
      f at *
  obtain ⟨⟨hkd, k, hk⟩, hd, hf, hg, h1⟩ := hcs
  rw [hk] at *
  obtain ⟨hl, hX⟩ := B.lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id e f t).const_mul g) (mul_ne_zero hg hf)
    (hF.mono fun v h => h.1.2)
  have hL := B.ln_ne _ hl h1
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  have hW : -(f * g * I.ln F * d⁻¹) ≠ 0 := by simp [hf, hg, hL, hd]
  have ew : ∀ x, -(f * g * I.ln F * (c + d * x) * d⁻¹) = -(f * g * I.ln F * d⁻¹ * (c + d * x)) :=
    fun x => by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h5 : P.powDefined (-(f * g * I.ln F * d⁻¹)) (k + 1) := e2 ▸ K.int_defined _ _ hW
  have h3 : ∀ x, P.powDefined (c + d * x) m → P.powDefined (c + d * x) (m + -k) := fun x h => by
    simpa using K.shift_defined _ m (-k) h
  simp only [ew]
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h4 := hOff _ h.2.2
    simp [h3 v h.1.1, h4.1, h4.2 k, h5, hA, hd, hl, hkd, h.1.1, A.ne_zero _ _ h5, A.ne_zero _ _ (h4.2 k)]
  have hz := (hOff _ hF.self_of_nhds.2.2).1
  have hu := K.ne_zero _ _ hF.self_of_nhds.1.1
  have H := hasDerivAt_mul_pow_neg_mul_incompleteGamma gp K A (linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).2
    (((hasDerivAt_const_add_const_mul_id c d t).const_mul (f * g * I.ln F * d⁻¹)).fun_neg) hz.2
    hz.1 (by rw [(linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).1]; ring)
  refine ((H.const_mul (-(P.pow F (g * (e + -(c * f * d⁻¹))) * d⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (hF.mono fun x h => ?_)
  · have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
        I.exp (- -(f * g * I.ln F * d⁻¹ * (c + d * t))) := by
      rw [← C.exp_add]
      congr 1
      field_simp
      ring
    rw [(hX _).2, (hX _).2, hE, (linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).1]
    field_simp
  · have hx := K.ne_zero _ _ h.1.1
    have h6 : ∀ u, u ≠ 0 → P.pow u (m + 1) = P.pow u (m + -k) * u ^ (k + 1) := fun u hu => by
      rw [← K.pow_add_int _ _ _ hu]
      congr 1
      push_cast
      ring
    have h7 : -(f * g * I.ln F * d⁻¹ * (c + d * x)) = -(f * g * I.ln F * d⁻¹) * (c + d * x) := by ring
    have h8 := A.ne_zero _ _ ((hOff _ h.2.2).2 k)
    dsimp only
    rw [h6 _ hx, h6 _ (h7 ▸ mul_ne_zero hW hx), e2, K.pow_int, h7, mul_zpow]
    rw [h7] at h8
    have h9 := zpow_ne_zero (k + 1) hW
    have h10 := zpow_ne_zero (k + 1) hx
    generalize (-(f * g * I.ln F * d⁻¹)) ^ (k + 1) = a1 at *
    generalize (c + d * x) ^ (k + 1) = a2 at *
    field_simp

end

theorem rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain.heads
    rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain.heads, rubi02_01Rule007LinearPowerTimesExpClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain_local (Off := fun z : ℝ => z ≠ 0 ∧ (0 < z ∨ ∃ k : ℤ, env "m" = k ∧ 0 ≤ (k : ℝ))) (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain.heads, rubi02_01Rule007LinearPowerTimesExpClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) env
      (fun c h => hcs c (by
        simp only [rubi02_01Rule007LinearPowerTimesExpClosedForm, rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain, List.mem_append, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        intro z hz
        rcases hz.2 with hp | ⟨k, hk, hk0⟩
        · exact ⟨⟨.inl hp, .inl hp⟩, fun _ => .inl hp⟩
        · rw [hk]
          have K := PowerDerivativeLaws.realWithHeads E
          have hEq : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; rfl
          refine ⟨⟨hEq ▸ K.int_defined _ _ hz.1, ?_⟩, fun j => ?_⟩
          · rw [hEq]
            exact mem_realIncompleteGammaDomain_of_pos_int (k + 1) (by push_cast; linarith) z
          · simpa only [Int.cast_add, Int.cast_neg] using K.int_defined z (k + -j) hz.1) (by
        simp [rubi02_01Rule007LinearPowerTimesExpClosedFormWithRealGammaDomain, rubi02_01Rule007LinearPowerTimesExpClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one,
          (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, -eventually_and] at hcs hF ⊢
        obtain ⟨hc1, hc2, hShift, hd, hf, hg, hOne⟩ := hcs
        have B := ExponentialBaseLaws.real E
        have K := PowerDerivativeLaws.realWithHeads E
        have hX := B.lnDefined_of_exponent_deriv_ne_zero
          ((hasDerivAt_const_add_const_mul_id (env "e") (env "f") t).const_mul (env "g"))
          (mul_ne_zero hg hf) (hF.mono fun v h => h.2)
        have hl := hX.1
        have hlog := B.ln_ne _ hl hOne
        refine hF.mono fun v h => ⟨h, ⟨hl, .inl hd⟩, ?_, ?_⟩
        · simp [hf, hg, hd, hlog, K.ne_zero _ _ h.1]
        · by_cases hi : ∃ k : ℤ, env "m" = k
          · obtain ⟨k, hk⟩ := hi
            have hp := hc2.resolve_right (fun h => h k hk)
            rw [hk] at hp
            have hpk : (0 : ℝ) ≤ (k : ℝ) := hp.elim le_of_lt fun e => e.ge
            exact .inr ⟨k, hk, by exact_mod_cast hpk⟩
          · have hp := (hc1.resolve_left hi).2
            have hu : 0 < env "c" + env "d" * v := h.1.resolve_right fun h => hi h.2
            exact .inl (mul_neg_of_neg_of_pos hp hu))⟩

end OSR.Rubi
