module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules014To099
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! Real incomplete-gamma antiderivatives, including positive integral orders across the cut. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def expGammaRealConditions (s : Expr) : List Condition :=
  let sign : Condition := .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F")))
  let even : Condition := .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
  [.or (.int s) sign, .or (.int s) even, .or (.gt s (.int 0)) sign, .or (.gt s (.int 0)) even]

private theorem exp_gamma_real_domain (E : HeadInterpretation ℝ) {z s : ℝ} (hz : z ≠ 0)
    (h : (∃ k : ℤ, s = k) ∧ 0 < s ∨ 0 < z) :
    (PowerExtension.realWithHeads E).powDefined z s ∧ z ∈ realIncompleteGammaDomain s := by
  rcases h with ⟨⟨k, rfl⟩, hk⟩ | hz
  · exact ⟨(PowerDerivativeLaws.realWithHeads E).int_defined _ _ hz,
      mem_realIncompleteGammaDomain_of_pos_int k hk z⟩
  · exact ⟨.inl hz, .inl hz⟩


/-- The gamma argument is positive, or its order is a positive integer. -/
def rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain : CalculusRule := { rubi02_03Rule014ExpOfBinomialInLinearClosedForm with
  id := "integration.rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain"
  conditions := expGammaRealConditions (.pow (.var "n") (.int (-1))) ++ rubi02_03Rule014ExpOfBinomialInLinearClosedForm.conditions
  offCutComplex := [] }

noncomputable def rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads : List HeadSemantics := rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

private theorem rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain_local (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule014ExpOfBinomialInLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.body ∧
      ∀ e ∈ rubi02_03Rule014ExpOfBinomialInLinearClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        P.powDefined (evalWithPowers I P (Function.update env "x" v) e) ((env "n")⁻¹) ∧
        evalWithPowers I P (Function.update env "x" v) e ∈ DG ((env "n")⁻¹)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.body) t := by
  simp [rubi02_03Rule014ExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, K.pow_neg_one,
    -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hb, hd, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.1 (hF.mono fun v h => h.1.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := h.2.2
    simp [h2, (hX.2 a).1, h.1.1, h.2.1, hd, hn, A.ne_zero _ _ h2.1]
  have h2 := hF.self_of_nhds.1.1
  have hu := K.ne_zero _ _ h2
  have hV := A.ne_zero _ _ h2
  have H := Section02_03.hasDerivAt_incompleteGamma_of_exponential K A gp (hasDerivAt_const_add_const_mul_id c d t) (hasDerivAt_linear_pow_div K h2) (by field_simp)
    (hF.self_of_nhds.2.2)
  refine ((H.const_mul (-(P.pow F a * (d * n)⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
      b * P.pow (c + d * t) n * I.ln F by ring]
    field_simp
  · simp only [mul_inv]
    ring

end

theorem rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads
    rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads, rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain_local (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads, rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) env
      (fun c h => hcs c (by
        simp only [rubi02_03Rule014ExpOfBinomialInLinearClosedForm, rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain, List.mem_append, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PositiveBasePowerLaws.real E
        have K := PowerDerivativeLaws.realWithHeads E
        have B := ExponentialBaseLaws.real E
        have A := PowerAlgebraLaws.real_with_heads E
        simp [rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain, rubi02_03Rule014ExpOfBinomialInLinearClosedForm, expGammaRealConditions, ConditionHoldsWithPowers, DefinedWithPowers,
          evalWithPowers, K.pow_neg_one, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq,
          -eventually_and] at hcs hF ⊢
        obtain ⟨h1, h2, h3, h4, hcs⟩ := hcs
        have hDomain : ((∃ k : ℤ, (env "n")⁻¹ = k) ∧ 0 < (env "n")⁻¹) ∨
            ((FieldInterpretation.real.withHeadInterpretation E).lt
              (env "b" * (FieldInterpretation.real.withHeadInterpretation E).ln (env "F")) 0 ∧
              ((∀ k : ℤ, env "n" ≠ k) ∨ ∃ k : ℤ, env "n" * (2 : ℝ)⁻¹ = k)) := by
          by_cases hi : ∃ k : ℤ, (env "n")⁻¹ = k
          · rcases h3 with hp | hs
            · exact .inl ⟨hi, hp.2⟩
            · rcases h4 with hp | he
              · exact .inl ⟨hi, hp.2⟩
              · exact .inr ⟨hs.2, he⟩
          · exact .inr ⟨(h1.resolve_left fun h => hi h.2).2, h2.resolve_left fun h => hi h.2⟩
        casesm* _ ∧ _
        have hB : env "b" ≠ 0 := by assumption
        have hOne : env "F" ≠ 1 := by assumption
        have hX := B.monomial K A hB (by assumption) (by assumption)
          (hF.self_of_nhds.1) (hF.mono fun _ h => h.2)
        have hlog := hX.1
        have hln := B.ln_ne _ hlog hOne
        refine hF.mono fun v h => ?_
        have hPow := h.1
        have hNonzero := A.ne_zero _ _ hPow
        refine ⟨h, ⟨hPow, hlog⟩, exp_gamma_real_domain E
          (z := -(env "b" * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "n") *
            (FieldInterpretation.real.withHeadInterpretation E).ln (env "F"))) (by simp [hB, hNonzero, hln]) ?_⟩
        refine hDomain.imp_right fun h => ?_
        have hz : 0 < (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "n") :=
          T.even _ _ h.2 hPow
        have hs : env "b" * (FieldInterpretation.real.withHeadInterpretation E).ln (env "F") < 0 := h.1
        rw [mul_right_comm]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos hs hz))⟩


/-- The gamma argument is positive, or its order is a positive integer. -/
def rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain : CalculusRule := { rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm with
  id := "integration.rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain"
  conditions := expGammaRealConditions (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) ++ rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions
  offCutComplex := [] }

noncomputable def rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads : List HeadSemantics := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

private theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain_local (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.body ∧
      ∀ e ∈ rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        P.powDefined (evalWithPowers I P (Function.update env "x" v) e) ((env "m" + 1) * (env "n")⁻¹) ∧
        evalWithPowers I P (Function.update env "x" v) e ∈ DG ((env "m" + 1) * (env "n")⁻¹)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.body) t := by
  simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, K.pow_neg_one,
    -eventually_and] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨he, hb, hd, hf, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.2.1 (hF.mono fun v h => h.1.2.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := h.2.2
    have h3 : P.powDefined (e + f * v) (m + 1) := by simpa using K.shift_defined _ m 1 h.1.1
    simp [h2, h3, (hX.2 a).1, h.2.1, hf, hn, A.ne_zero _ _ h2.1]
  have h2 := hF.self_of_nhds.1.2.1
  have hu := K.ne_zero _ _ h2
  have hV := A.ne_zero _ _ h2
  obtain ⟨hq, H2⟩ := linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1
  have hx : e + f * t = f * (c + d * t) * d⁻¹ := by
    field_simp
    linear_combination he
  have H := Section02_03.hasDerivAt_incompleteGamma_of_exponential K A gp H2 (hasDerivAt_linear_pow_div K h2) (by rw [hq, hx]; field_simp)
    (hF.self_of_nhds.2.2)
  refine ((H.const_mul (-(P.pow F a * (f * n)⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
      b * P.pow (c + d * t) n * I.ln F by ring, hq, hx]
    field_simp
  · simp only [mul_inv]
    ring

/-- A positive integer gamma shape permits the written gamma argument on the cut. -/
def rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut : CalculusRule :=
  { rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm with
    id := "integration.rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut"
    offCutComplex := []
    conditions := .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) :: .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0) :: rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions }

noncomputable def rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut.heads : List HeadSemantics := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads

theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut.heads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut .complex := by
  refine holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide)
    ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut.heads, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma],
      fun E hE env hc t hF => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have B := ExponentialBaseLaws.complex E
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (show E.Admits HeadSemantics.complex [Heads.incompleteGamma] from hE)
  have hc₀ : ∀ c ∈ rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c :=
    fun c hm => hc c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  refine rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain_local K A (TrigAndExpLaws.complexWithHeads E) B gc
    (Section08_06.IncompleteGammaPowerLaws.complex E) env hc₀ t ?_
  simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithIntegralGammaShapeAcrossComplexCut, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨⟨_, k, hk⟩, ⟨_, hpos⟩, -, hb, hd, -, hn, h1⟩ := hc
  have hs : (env "m" + 1) * (env "n")⁻¹ = (k : ℂ) := (I.toInt?_eq _ _).1 hk
  have hkpos : (0 : ℂ).re < (k : ℂ).re := by rw [← hs]; exact hpos.2.2
  have H := B.monomial K A hb hd hn hF.self_of_nhds.2.1 (hF.mono fun _ h => h.2.2)
  have hL := B.ln_ne _ H.1 h1
  refine hF.mono fun v h => ⟨h, ⟨h.2.1, H.1⟩, ?_⟩
  rw [hs]
  exact ⟨.inr ⟨neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb (A.ne_zero _ _ h.2.1)) hL), k, rfl⟩,
    mem_incompleteGammaDomain_of_pos_int k hkpos _⟩

end

theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads
    rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain_local (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain.heads, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) env
      (fun c h => hcs c (by
        simp only [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain, List.mem_append, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PositiveBasePowerLaws.real E
        have K := PowerDerivativeLaws.realWithHeads E
        have B := ExponentialBaseLaws.real E
        have A := PowerAlgebraLaws.real_with_heads E
        simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, expGammaRealConditions, ConditionHoldsWithPowers, DefinedWithPowers,
          evalWithPowers, K.pow_neg_one, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq,
          -eventually_and] at hcs hF ⊢
        obtain ⟨h1, h2, h3, h4, hcs⟩ := hcs
        have hDomain : ((∃ k : ℤ, (env "m" + 1) * (env "n")⁻¹ = k) ∧ 0 < (env "m" + 1) * (env "n")⁻¹) ∨
            ((FieldInterpretation.real.withHeadInterpretation E).lt
              (env "b" * (FieldInterpretation.real.withHeadInterpretation E).ln (env "F")) 0 ∧
              ((∀ k : ℤ, env "n" ≠ k) ∨ ∃ k : ℤ, env "n" * (2 : ℝ)⁻¹ = k)) := by
          by_cases hi : ∃ k : ℤ, (env "m" + 1) * (env "n")⁻¹ = k
          · rcases h3 with hp | hs
            · exact .inl ⟨hi, hp.2⟩
            · rcases h4 with hp | he
              · exact .inl ⟨hi, hp.2⟩
              · exact .inr ⟨hs.2, he⟩
          · exact .inr ⟨(h1.resolve_left fun h => hi h.2).2, h2.resolve_left fun h => hi h.2⟩
        casesm* _ ∧ _
        have hB : env "b" ≠ 0 := by assumption
        have hOne : env "F" ≠ 1 := by assumption
        have hX := B.monomial K A hB (by assumption) (by assumption)
          (hF.self_of_nhds.2.1) (hF.mono fun _ h => h.2.2)
        have hlog := hX.1
        have hln := B.ln_ne _ hlog hOne
        refine hF.mono fun v h => ?_
        have hPow := h.2.1
        have hNonzero := A.ne_zero _ _ hPow
        refine ⟨h, ⟨hPow, hlog⟩, exp_gamma_real_domain E
          (z := -(env "b" * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "n") *
            (FieldInterpretation.real.withHeadInterpretation E).ln (env "F"))) (by simp [hB, hNonzero, hln]) ?_⟩
        refine hDomain.imp_right fun h => ?_
        have hz : 0 < (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "n") :=
          T.even _ _ h.2 hPow
        have hs : env "b" * (FieldInterpretation.real.withHeadInterpretation E).ln (env "F") < 0 := h.1
        rw [mul_right_comm]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos hs hz))⟩

/-- Keep the original affine power and gamma argument together rather than splitting their powers. -/
def rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactor : CalculusRule := { rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedForm with
  id := "integration.rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactor"
  result := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain.result
  conditions := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain.conditions }

noncomputable def rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactor.heads : List HeadSemantics := rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedForm.heads

theorem rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactor.heads rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactor .real :=
  rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain_holds_real

/-- The same unsplit formula off the varying gamma argument's complex cut. -/
def rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactorOffCut : CalculusRule := { rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactor with
  id := "integration.rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactorOffCut"
  conditions := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions
  offCutComplex := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.offCutComplex }

noncomputable def rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactorOffCut.heads : List HeadSemantics := rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedForm.heads

theorem rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactorOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactorOffCut.heads rubi02_03Rule024LinearPowerTimesExpOfBinomialInLinearClosedFormWithUnsplitGammaPrefactorOffCut .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_off_all_cuts

end OSR.Rubi
