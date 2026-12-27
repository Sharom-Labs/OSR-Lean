module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules014To099
public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_06.LemmasGammaAndIncompleteGammaPowers
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.Lemmas
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: `ExpIntegralEi` and the incomplete gamma function off their branch cuts

Each rule is proved once, where `Off` holds for the argument `z` of the special function: over ℂ
`Off z` says that `z` is off the negative real axis, and over ℝ that the result has a value at `z`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ei : 𝕜 → 𝕜} {DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜} {Off : 𝕜 → Prop}

omit [CharZero 𝕜] in
/-- The derivative of `N w^(-s) Γ(s, w)` for `w = -b V ln(F)`, where `N' / N = s V' / V`. -/
theorem Section02_03.hasDerivAt_incompleteGamma_of_exponential (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    {N V : 𝕜 → 𝕜} {N' V' b l s t : 𝕜} (hN : HasDerivAt N N' t) (hV : HasDerivAt V V' t)
    (h : N' * V t = s * V' * N t)
    (hw : P.powDefined (-(b * V t * l)) s ∧ -(b * V t * l) ∈ DG s) :
    HasDerivAt (fun v => N v * (P.pow (-(b * V v * l)) s)⁻¹ * Γ₂ s (-(b * V v * l)))
      (-(N t * I.exp (b * V t * l) * V' * (V t)⁻¹)) t := by
  have h0 := K.ne_zero _ _ hw.1
  have h1 : b ≠ 0 := fun h => h0 (by simp [h])
  have h2 : l ≠ 0 := fun h => h0 (by simp [h])
  have h3 : V t ≠ 0 := fun h => h0 (by simp [h])
  refine (hasDerivAt_mul_pow_neg_mul_incompleteGamma gp K A hN ((hV.const_mul b).mul_const l).fun_neg hw.2 hw.1
    (by linear_combination -b * l * h)).congr_deriv ?_
  rw [neg_neg]
  field_simp

theorem Section02_03.real_neg_of_eq_neg_of_pos {E : HeadInterpretation ℝ} {u v : ℝ} (h : (FieldInterpretation.real.withHeadInterpretation E).lt 0 u) (e : v = -u) : v < 0 :=
  have h : (0 : ℝ) < u := h
  e ▸ neg_neg_of_pos h

/-- `u ^ n` is not constant. -/
theorem Section02_03.hasNonzeroDerivativeNear_linear_pow (E : HeadInterpretation ℂ) {c d n t : ℂ} (hd : d ≠ 0) (hn : n ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c + d * v) n) :
    HasNonzeroDerivativeNear t fun v => (PowerExtension.complexWithHeads E).pow (c + d * v) n :=
  (((HasNonzeroDerivativeNear.var t).const_mul hd).const_add c).pow hn h

/-- RUBI 2.3 #12 -/
theorem rubi02_03Rule014ExpOfBinomialInLinearClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule014ExpOfBinomialInLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.body ∧
      ∀ e ∈ rubi02_03Rule014ExpOfBinomialInLinearClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule014ExpOfBinomialInLinearClosedForm.body) t := by
  simp [rubi02_03Rule014ExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hb, hd, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.1 (hF.mono fun v h => h.1.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := hOff _ h.2.2 n⁻¹
    simp [h2, (hX.2 a).1, h.1.1, h.2.1, hd, hn, A.ne_zero _ _ h2.1]
  have h2 := hF.self_of_nhds.1.1
  have hu := K.ne_zero _ _ h2
  have hV := A.ne_zero _ _ h2
  have H := Section02_03.hasDerivAt_incompleteGamma_of_exponential K A gp (hasDerivAt_const_add_const_mul_id c d t) (hasDerivAt_linear_pow_div K h2) (by field_simp)
    (hOff _ hF.self_of_nhds.2.2 n⁻¹)
  refine ((H.const_mul (-(P.pow F a * (d * n)⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
      b * P.pow (c + d * t) n * I.ln F by ring]
    field_simp
  · simp only [mul_inv]
    ring

theorem rubi02_03Rule014ExpOfBinomialInLinearClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule014ExpOfBinomialInLinearClosedFormNondegenerate.heads
    rubi02_03Rule014ExpOfBinomialInLinearClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule014ExpOfBinomialInLinearClosedFormNondegenerate.heads, rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_03Rule014ExpOfBinomialInLinearClosedForm_result_hasDerivAt_integrand (Off := (0 < ·)) (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_03Rule014ExpOfBinomialInLinearClosedFormNondegenerate.heads, rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rubi02_03Rule014ExpOfBinomialInLinearClosedForm, rubi02_03Rule014ExpOfBinomialInLinearClosedFormNondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PositiveBasePowerLaws.real E
        simp [rubi02_03Rule014ExpOfBinomialInLinearClosedFormNondegenerate, rubi02_03Rule014ExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one,
          (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, -eventually_and] at hcs hF ⊢
        casesm* _ ∧ _
        have L : (FieldInterpretation.real.withHeadInterpretation E).lnDefined (env "F") := ‹_›
        refine hF.mono fun v h => ⟨h, ⟨h.1, L⟩, ?_⟩
        exact Section02_03.real_neg_of_eq_neg_of_pos (T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h.1)) (by ring))⟩

theorem rubi02_03Rule014ExpOfBinomialInLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads rubi02_03Rule014ExpOfBinomialInLinearClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_03Rule014ExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨hb, hd, hn, h1⟩ := hcs
      have hX := (ExponentialBaseLaws.complex E).monomial K (PowerAlgebraLaws.complex_with_heads E) hb hd hn hF.self_of_nhds.1
        (hF.mono fun v h => h.2)
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hX.1 h1
      exact ⟨hF.mono fun v h => ⟨h.1, hX.1⟩, ((Section02_03.hasNonzeroDerivativeNear_linear_pow E hd hn (hF.mono fun v h => h.1)).const_mul
        (neg_ne_zero.2 (mul_ne_zero hb hL))).congr fun v => by ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_03Rule014ExpOfBinomialInLinearClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi02_03Rule014ExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

omit [CharZero 𝕜] in
/-- RUBI 2.3 #14 -/
theorem rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (ei : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hOff : ∀ z, Off z → z ∈ DE)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.body ∧
      ∀ e ∈ rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.body) t := by
  simp [rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ei.head, ei.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f at *
  obtain ⟨he, hb, hd, hf, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.1.1 (hF.mono fun v h => h.1.1.2)
  have hL := B.ln_ne _ hX.1 h1
  refine ⟨hF.mono fun v h => ⟨⟨(hX.2 a).1, ⟨h.2.1, hOff _ h.2.2⟩⟩, .inl ⟨hf, hn⟩⟩, ?_⟩
  have h2 := hF.self_of_nhds.1.1.1
  have hu := K.ne_zero _ _ h2
  have hV := A.ne_zero _ _ h2
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ (hOff _ hF.self_of_nhds.2.2)
  have H := hG.comp t (((hasDerivAt_linear_pow_div K h2).const_mul b).mul_const (I.ln F))
  refine ((H.const_mul _).mul_const _).congr_deriv ?_
  have hx : e + f * t = f * (c + d * t) * d⁻¹ := by
    field_simp
    linear_combination he
  rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
    b * P.pow (c + d * t) n * I.ln F by ring, ← hG', hx]
  field_simp

theorem rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.heads rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.heads, Heads.expIntegralEi], fun E hE env hcs t hF =>
    rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_result_hasDerivAt_integrand (Off := (· ≠ 0)) (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real (hE.of_single_head (by simp [rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.heads]))) (fun _ h => h) env hcs t (by
        have K := PowerDerivativeLaws.realWithHeads E
        have A := PowerAlgebraLaws.real_with_heads E
        simp [rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hcs hF ⊢
        obtain ⟨-, hb, hd, -, hn, h1⟩ := hcs
        have hX := (ExponentialBaseLaws.real E).monomial K A hb hd hn hF.self_of_nhds.1.1 (hF.mono fun v h => h.1.2)
        exact hF.mono fun v h => ⟨h, ⟨h.1.1, hX.1⟩, by
          simp [hb, A.ne_zero _ _ h.1.1, (ExponentialBaseLaws.real E).ln_ne _ hX.1 h1]⟩)⟩

theorem rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.heads rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.heads, Heads.expIntegralEi], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨-, hb, hd, -, hn, h1⟩ := hcs
      have hX := (ExponentialBaseLaws.complex E).monomial K (PowerAlgebraLaws.complex_with_heads E) hb hd hn hF.self_of_nhds.1.1
        (hF.mono fun v h => h.1.2)
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hX.1 h1
      exact ⟨hF.mono fun v h => ⟨h.1.1, hX.1⟩, ((Section02_03.hasNonzeroDerivativeNear_linear_pow E hd hn (hF.mono fun v h => h.1.1)).const_mul
        (mul_ne_zero hb hL)).congr fun v => by ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (hE.of_single_head (by simp [rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm.heads]))) (fun _ h => h))⟩⟩

/-- RUBI 2.3 #21 -/
theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.body ∧
      ∀ e ∈ rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.body) t := by
  simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨he, hb, hd, hf, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.2.1 (hF.mono fun v h => h.1.2.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := hOff _ h.2.2 ((m + 1) * n⁻¹)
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
    (hOff _ hF.self_of_nhds.2.2 ((m + 1) * n⁻¹))
  refine ((H.const_mul (-(P.pow F a * (f * n)⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
      b * P.pow (c + d * t) n * I.ln F by ring, hq, hx]
    field_simp
  · simp only [mul_inv]
    ring

theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate.heads
    rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate.heads, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm_result_hasDerivAt_integrand (Off := (0 < ·)) (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate.heads, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PositiveBasePowerLaws.real E
        simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedFormNondegenerate, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one,
          (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, -eventually_and] at hcs hF ⊢
        casesm* _ ∧ _
        have L : (FieldInterpretation.real.withHeadInterpretation E).lnDefined (env "F") := ‹_›
        refine hF.mono fun v h => ⟨h, ⟨h.2.1, L⟩, ?_⟩
        exact Section02_03.real_neg_of_eq_neg_of_pos (T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h.2.1)) (by ring))⟩

theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads, Heads.incompleteGamma], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨-, hb, hd, -, hn, h1⟩ := hcs
      have hX := (ExponentialBaseLaws.complex E).monomial K (PowerAlgebraLaws.complex_with_heads E) hb hd hn hF.self_of_nhds.2.1
        (hF.mono fun v h => h.2.2)
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hX.1 h1
      exact ⟨hF.mono fun v h => ⟨h.2.1, hX.1⟩, ((Section02_03.hasNonzeroDerivativeNear_linear_pow E hd hn (hF.mono fun v h => h.2.1)).const_mul
        (neg_ne_zero.2 (mul_ne_zero hb hL))).congr fun v => by ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

theorem rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm.heads rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) rubi02_03Rule025LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_off_all_cuts

/-- `b + 2 c x` is not 0 where `1/(d + e x)` is defined. -/
theorem Section02_03.quadratic_derivative_ne_zero_of_linear_inv_defined (K : PowerDerivativeLaws I P) {b c d e v : 𝕜} (hbc : b * e + -(2 * c * d) = 0) (hc : c ≠ 0)
    (he : e ≠ 0) (h : ¬d + e * v = 0 ∨ P.powDefined (d + e * v) (-1)) : b + 2 * c * v ≠ 0 := by
  have hu := K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  rw [show b + 2 * c * v = 2 * c * (d + e * v) * e⁻¹ by field_simp; linear_combination hbc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hu) (inv_ne_zero he)

theorem Section02_03.isExponentialBase_of_eventually_quadratic_exponent_defined (B : ExponentialBaseLaws I P) (K : PowerDerivativeLaws I P) {F a b c d e t : 𝕜}
    (hbc : b * e + -(2 * c * d) = 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, P.powDefined F (a + b * v + c * v ^ 2) ∧
      (¬d + e * v = 0 ∨ P.powDefined (d + e * v) (-1))) : IsExponentialBase I P F := by
  have hq : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((hasDerivAt_const_add_const_mul_id a b t).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  exact B.lnDefined_of_exponent_deriv_ne_zero hq (quadratic_derivative_ne_zero_of_linear_inv_defined K hbc hc he hF.self_of_nhds.2) (hF.mono fun v h => h.1)

/-- RUBI 2.3 #41 -/
theorem rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (ei : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hOff : ∀ z, Off z → z ∈ DE)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.body ∧
      ∀ e ∈ rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.body) t := by
  simp [rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ei.head, ei.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hbc, hc, he, h1⟩ := hcs
  have hx : ∀ x, b + 2 * c * x = 2 * c * (d + e * x) * e⁻¹ := fun x => by
    field_simp
    linear_combination hbc
  have hu0 : d + e * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds.1.2
  have hX := Section02_03.isExponentialBase_of_eventually_quadratic_exponent_defined B K hbc hc he (hF.mono fun v h => h.1)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · simp [he, hc, (hX.2 _).1, h.2.1, hOff _ h.2.2]
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ (hOff _ hF.self_of_nhds.2.2)
  have H := hG.comp t ((((hasDerivAt_const_add_const_mul_id b (2 * c) t).fun_pow 2).mul_const (I.ln F)).mul_const
    (c⁻¹ * 4⁻¹))
  refine (H.const_mul _).congr_deriv ?_
  rw [show a + b * t + c * t ^ 2 = a + -(b ^ 2 * (c⁻¹ * 4⁻¹)) + (b + 2 * c * t) ^ 2 * (c⁻¹ * 4⁻¹) by
    field_simp; ring, hX.add C (a + _) ((b + 2 * c * t) ^ 2 * _), (hX.2 ((b + 2 * c * t) ^ 2 * _)).2,
    show I.ln F * ((b + 2 * c * t) ^ 2 * (c⁻¹ * 4⁻¹)) = (b + 2 * c * t) ^ 2 * I.ln F * (c⁻¹ * 4⁻¹) by ring,
    ← hG']
  simp only [hx]
  push_cast
  field_simp

theorem rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.heads rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.heads, Heads.expIntegralEi], fun E hE env hcs t hF =>
    rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm_result_hasDerivAt_integrand (Off := (· ≠ 0)) (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real (hE.of_single_head (by simp [rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.heads]))) (fun _ h => h) env hcs t (by
        have K := PowerDerivativeLaws.realWithHeads E
        simp [rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
        generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
        obtain ⟨hbc, hc, he, h1⟩ := hcs
        have hX := Section02_03.isExponentialBase_of_eventually_quadratic_exponent_defined (ExponentialBaseLaws.real E) K hbc hc he hF
        exact hF.mono fun v h => ⟨h, ⟨hX.1, .inl hc⟩, by
          simp [Section02_03.quadratic_derivative_ne_zero_of_linear_inv_defined K hbc hc he h.2, hc, (ExponentialBaseLaws.real E).ln_ne _ hX.1 h1]⟩)⟩

theorem rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.heads rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.heads, Heads.expIntegralEi], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
      obtain ⟨hbc, hc, he, h1⟩ := hcs
      have hX := Section02_03.isExponentialBase_of_eventually_quadratic_exponent_defined (ExponentialBaseLaws.complex E) K hbc hc he hF
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hX.1 h1
      have h2 : HasNonzeroDerivativeNear t fun v => (b + 2 * c * v) ^ 2 :=
        ((((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero two_ne_zero hc)).const_add b).comp (g := (· ^ 2))
          (g' := fun u => 2 * u) (hF.mono fun v h => ⟨by simpa using hasDerivAt_pow 2 (b + 2 * c * v),
            mul_ne_zero two_ne_zero (Section02_03.quadratic_derivative_ne_zero_of_linear_inv_defined K hbc hc he h.2)⟩))
      exact ⟨⟨hX.1, .inl hc⟩, (h2.const_mul (c := _ * (c⁻¹ * 4⁻¹))
        (mul_ne_zero hL (mul_ne_zero (inv_ne_zero hc) (by norm_num)))).congr
          fun v => by ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (hE.of_single_head (by simp [rubi02_03Rule045ExpOfQuadraticOverLinearClosedForm.heads]))) (fun _ h => h))⟩⟩

omit [CharZero 𝕜] in
/-- The derivative of `(c (a + b x) ^ n) ^ m`. -/
theorem Section02_03.hasDerivAt_scaled_linear_power_power (K : PowerDerivativeLaws I P) {a b c n m t : 𝕜} (h1 : P.powDefined (a + b * t) n)
    (h2 : P.powDefined (c * P.pow (a + b * t) n) m) :
    HasDerivAt (fun v => P.pow (c * P.pow (a + b * v) n) m)
      (m * n * b * P.pow (c * P.pow (a + b * t) n) m / (a + b * t)) t := by
  have h3 := K.ne_zero _ _ h2
  have h4 := K.ne_zero _ _ h1
  have h5 := left_ne_zero_of_mul h3
  have h6 := right_ne_zero_of_mul h3
  refine (hasDerivAt_pow_of_hasDerivAt K ((hasDerivAt_linear_pow_div K h1).const_mul c) h2).congr_deriv ?_
  field_simp

omit [CharZero 𝕜] in
theorem Section02_03.isExponentialBase_nested_monomial (B : ExponentialBaseLaws I P) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {F a b c d n m t : 𝕜} (hb : b ≠ 0) (hd : d ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : P.powDefined (a + b * t) n) (h2 : P.powDefined (c * P.pow (a + b * t) n) m)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (d * P.pow (c * P.pow (a + b * v) n) m)) : IsExponentialBase I P F :=
  B.lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_scaled_linear_power_power K h1 h2).const_mul d) (mul_ne_zero hd (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hm hn) hb) (A.ne_zero _ _ h2)) (K.ne_zero _ _ h1))) h

/-- Rubi 4.17.3.0 2.3 #99 -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule099ExpOfLinearPowerClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule099ExpOfLinearPowerClosedForm.body ∧
      ∀ e ∈ rubi02_03Rule099ExpOfLinearPowerClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule099ExpOfLinearPowerClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule099ExpOfLinearPowerClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule099ExpOfLinearPowerClosedForm.body) t := by
  simp [rubi02_03Rule099ExpOfLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨hb, hd, hm, hn, h1⟩ := hcs
  have h2 := hF.self_of_nhds.1.1
  have hX := Section02_03.isExponentialBase_nested_monomial B K A hb hd hm hn h2.1 h2.2 (hF.mono fun v h => h.1.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h3 := hOff _ h.2.2 (n⁻¹ * m⁻¹)
    simp [h3, h.1.1, h.2.1, hb, hm, hn, A.ne_zero _ _ h3.1]
  have hu := K.ne_zero _ _ h2.1
  have hV := A.ne_zero _ _ h2.2
  have H := Section02_03.hasDerivAt_incompleteGamma_of_exponential K A gp (hasDerivAt_const_add_const_mul_id a b t) (Section02_03.hasDerivAt_scaled_linear_power_power K h2.1 h2.2)
    (by field_simp) (hOff _ hF.self_of_nhds.2.2 (n⁻¹ * m⁻¹))
  refine ((H.const_mul (-(b * m * n)⁻¹)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [(hX.2 _).2, mul_comm (I.ln F)]
    field_simp
  · simp only [mul_inv]
    ring

theorem rubi02_03Rule099ExpOfLinearPowerClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule099ExpOfLinearPowerClosedFormNondegenerate.heads
    rubi02_03Rule099ExpOfLinearPowerClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule099ExpOfLinearPowerClosedFormNondegenerate.heads, rubi02_03Rule099ExpOfLinearPowerClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_03Rule099ExpOfLinearPowerClosedForm_result_hasDerivAt_integrand (Off := (0 < ·)) (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_03Rule099ExpOfLinearPowerClosedFormNondegenerate.heads, rubi02_03Rule099ExpOfLinearPowerClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rubi02_03Rule099ExpOfLinearPowerClosedForm, rubi02_03Rule099ExpOfLinearPowerClosedFormNondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PositiveBasePowerLaws.real E
        simp [rubi02_03Rule099ExpOfLinearPowerClosedFormNondegenerate, rubi02_03Rule099ExpOfLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one,
          (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, -eventually_and] at hcs hF ⊢
        casesm* _ ∧ _
        have L : (FieldInterpretation.real.withHeadInterpretation E).lnDefined (env "F") := ‹_›
        refine hF.mono fun v h => ⟨h, ⟨h.1, L⟩, ?_⟩
        exact Section02_03.real_neg_of_eq_neg_of_pos (T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h.1.2)) (by ring))⟩

theorem rubi02_03Rule099ExpOfLinearPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule099ExpOfLinearPowerClosedForm.heads rubi02_03Rule099ExpOfLinearPowerClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["d"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule099ExpOfLinearPowerClosedForm.heads, Heads.incompleteGamma], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_03Rule099ExpOfLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨hb, hd, hm, hn, h1⟩ := hcs
      have h2 := hF.self_of_nhds.1
      have hX := Section02_03.isExponentialBase_nested_monomial (ExponentialBaseLaws.complex E) K (PowerAlgebraLaws.complex_with_heads E) hb hd hm hn h2.1 h2.2
        (hF.mono fun v h => h.2)
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hX.1 h1
      have hc : env "c" ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h2.2)
      exact ⟨hF.mono fun v h => ⟨h.1, hX.1⟩, ((((Section02_03.hasNonzeroDerivativeNear_linear_pow E hb hn (hF.mono fun v h => h.1.1)).const_mul
        hc).pow hm (hF.mono fun v h => h.1.2)).const_mul (neg_ne_zero.2 (mul_ne_zero hd hL))).congr
          fun v => by simp only [PowerExtension.complexWithHeads, PowerExtension.complex]; ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_03Rule099ExpOfLinearPowerClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (ExponentialBaseLaws.complex E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi02_03Rule099ExpOfLinearPowerClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

end OSR.Rubi
