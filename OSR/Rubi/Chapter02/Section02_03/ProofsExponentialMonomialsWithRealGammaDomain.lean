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


/-- At the representative of the negative affine ray `c+d*x = −1`, the written
Gamma argument is positive. This tests the actual power, including the sign of
odd integer orders, rather than inferring positivity from the base logarithm. -/
def gammaPositiveAtNegativeUnit : Condition :=
  .gt (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
    (.pow (.int (-1)) (.var "n"))) (.app1 .ln (.var "F"))) (.int 0)

private theorem gamma_positive_chart_near_negative_unit (E : HeadInterpretation ℝ)
    {F b c d n : ℝ} (hd : d ≠ 0) (hn : (PowerExtension.realWithHeads E).powDefined (-1) n)
    (hz : 0 < -(b * (PowerExtension.realWithHeads E).pow (-1) n * Real.log F)) :
    let x := (-1-c)/d
    ∀ᶠ v in 𝓝 x, (PowerExtension.realWithHeads E).powDefined (c+d*v) n ∧
      0 < -(b * (PowerExtension.realWithHeads E).pow (c+d*v) n * Real.log F) := by
  let x := (-1-c)/d
  have hU : c+d*x = -1 := by dsimp [x]; field_simp; ring
  have hC : ContinuousAt (fun v : ℝ => c+d*v) x := by fun_prop
  have K := PowerDerivativeLaws.realWithHeads E
  have hXP : (PowerExtension.realWithHeads E).powDefined (c+d*x) n := hU ▸ hn
  refine (hC.eventually (K.defined_nhds _ _ hXP)).and ?_
  have hpow : ContinuousAt (fun v => (PowerExtension.realWithHeads E).pow (c+d*v) n) x :=
    (K.deriv _ _ hXP).continuousAt.comp_of_eq hC rfl
  have hc := ((hpow.const_mul b).mul_const (Real.log F)).neg
  exact hc.eventually (lt_mem_nhds (a := 0) (by simpa [hU] using hz))

/-- The written gamma primitive on its positive real argument chart, including
odd orders on the negative affine ray. -/
def rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay : CalculusRule :=
  { rubi02_03Rule014ExpOfBinomialInLinearClosedForm with
    id := "integration.rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay"
    offCutComplex := []
    offCutReal := rubi02_03Rule014ExpOfBinomialInLinearClosedForm.offCutComplex
    conditions := gammaPositiveAtNegativeUnit :: rubi02_03Rule014ExpOfBinomialInLinearClosedForm.conditions }

noncomputable def rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads : List HeadSemantics :=
  rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads

theorem rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay_holds_real :
    rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.HoldsForAllExponentsWithHeads
      rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads .real :=
  .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads,
    rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have h := hc _ (List.mem_cons_self ..)
    have hd := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay,
      rubi02_03Rule014ExpOfBinomialInLinearClosedForm])
    simp [gammaPositiveAtNegativeUnit, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h hd
    have hx := gamma_positive_chart_near_negative_unit E (c := env "c") hd h.1.1 (by simpa [neg_mul] using h.2)
    refine ⟨_, hx.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · simp [rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule014ExpOfBinomialInLinearClosedForm,
        DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, h.1.2]
      exact hv.1
    · simpa [rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule014ExpOfBinomialInLinearClosedForm,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        hv.1, h.1.2, neg_mul] using hv.2
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.conditions
      (undefinedOnBranchCutsOf rubi02_03Rule014ExpOfBinomialInLinearClosedForm.body rubi02_03Rule014ExpOfBinomialInLinearClosedForm.offCutComplex) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.result
    intro env hc t hF
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    refine rubi02_03Rule014ExpOfBinomialInLinearClosedFormWithRealGammaDomain_local
      (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads,
        rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) env (fun c hm => hc c (List.mem_cons_of_mem _ hm)) t ?_
    refine hF.mono fun v hv => ?_
    obtain ⟨hs, hz⟩ := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    exact ⟨hs, fun e he => let h := hz e he; ⟨h.1, .inl h.2, .inl h.2⟩⟩

/-- At the same representative the extra affine weight must have a value.
The written proportionality makes this equivalent to weight definedness anywhere on the negative ray. -/
def gammaAffineWeightAtNegativeUnit : Condition := .defined
  (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.var "d") (.int (-1)))) (.var "m"))

/-- The written gamma primitive on its positive real argument chart, including
odd orders on the negative affine ray. -/
def rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay : CalculusRule :=
  { rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm with
    id := "integration.rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay"
    offCutComplex := []
    offCutReal := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.offCutComplex
    conditions := gammaPositiveAtNegativeUnit :: gammaAffineWeightAtNegativeUnit :: rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions }

noncomputable def rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads : List HeadSemantics :=
  rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads

theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay_holds_real :
    rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.HoldsForAllExponentsWithHeads
      rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads .real :=
  .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads,
    rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have h := hc _ (List.mem_cons_self ..)
    have hw := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have he := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm])
    have hd := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay,
      rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm])
    simp [gammaPositiveAtNegativeUnit, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h hd he
    have K := PowerDerivativeLaws.realWithHeads E
    simp [gammaAffineWeightAtNegativeUnit, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_neg_one, hd] at hw
    have hx := gamma_positive_chart_near_negative_unit E (c := env "c") hd h.1.1 (by simpa [neg_mul] using h.2)
    let x := (-1 - env "c") / env "d"
    have hAt : env "e" + env "f" * x = -(env "f" * (env "d")⁻¹) := by
      dsimp [x]
      field_simp
      linear_combination he
    have hC : ContinuousAt (fun v : ℝ => env "e" + env "f" * v) x := by fun_prop
    have hwF := hC.eventually (K.defined_nhds _ _ (show (PowerExtension.realWithHeads E).powDefined
      (env "e" + env "f" * x) (env "m") by rw [hAt]; exact hw.2))
    refine ⟨x, (hx.and hwF).mono fun v ⟨hv, hW⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm,
        DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, h.1.2]
      exact ⟨hW, hv.1⟩
    · simpa [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        hv.1, h.1.2, neg_mul] using hv.2
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.conditions
      (undefinedOnBranchCutsOf rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.body rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.offCutComplex) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.result
    intro env hc t hF
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    refine rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormWithRealGammaDomain_local
      (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay.heads,
        rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) env (fun c hm => hc c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) t ?_
    refine hF.mono fun v hv => ?_
    obtain ⟨hs, hz⟩ := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    exact ⟨hs, fun e he => let h := hz e he; ⟨h.1, .inl h.2, .inl h.2⟩⟩

private theorem gamma_negative_unit_sample :
    ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (fun _ => 3) gammaPositiveAtNegativeUnit := by
  have h := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  norm_num [gammaPositiveAtNegativeUnit, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, h]
  exact ⟨3, by norm_num⟩

theorem rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay_instance :
    let r := rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (fun _ => 3) c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (fun _ => 3) "x" (-2)) (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have hlog := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule014ExpOfBinomialInLinearClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | hc
    · subst c; exact gamma_negative_unit_sample
    rcases hc with h | h | h | h <;> subst c <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real]
  · norm_num [rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule014ExpOfBinomialInLinearClosedForm, DefinedWithPowers, evalWithPowers, Function.update, PowerExtension.realWithHeads, PowerExtension.real]
    exact ⟨3, by norm_num⟩
  · simp only [rubi02_03Rule014ExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule014ExpOfBinomialInLinearClosedForm, List.mem_singleton]
    rintro c rfl
    norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      Function.update, PowerExtension.realWithHeads, Real.rpow_natCast, hlog]
    exact ⟨3, by norm_num⟩

theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay_instance :
    let r := rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (fun _ => 3) c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (fun _ => 3) "x" (-2)) (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have hlog := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | hc
    · subst c; exact gamma_negative_unit_sample
    rcases hc with h | h | h | h | h | h | h <;> subst c <;>
      norm_num [gammaAffineWeightAtNegativeUnit, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_neg_one, intValue?_eq_some_iff]
    exact ⟨3, by norm_num⟩
  · norm_num [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, DefinedWithPowers, evalWithPowers, Function.update, PowerExtension.realWithHeads, PowerExtension.real]
    exact ⟨3, by norm_num⟩
  · simp only [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormOnPositiveGammaChartFromNegativeRay, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, List.mem_singleton]
    rintro c rfl
    norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      Function.update, PowerExtension.realWithHeads, Real.rpow_natCast, hlog]
    exact ⟨3, by norm_num⟩

end OSR.Rubi
