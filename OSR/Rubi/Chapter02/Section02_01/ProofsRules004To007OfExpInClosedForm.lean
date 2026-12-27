module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRules004To007
public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_06.LemmasGammaAndIncompleteGammaPowers
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.Lemmas
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: `ExpIntegralEi` and the incomplete gamma function off their branch cuts

Each rule is proved once, where `Off` holds for the argument `z` of the special function: over ℂ
`Off z` says that `z` is off the negative real axis, and over ℝ that the result has a value at `z`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ei : 𝕜 → 𝕜} {DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜} {Off : 𝕜 → Prop}

/-- RUBI 2.1 #3 -/
theorem rubi02_01Rule004ExpOverLinearClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (ei : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hOff : ∀ z, Off z → z ∈ DE)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_01Rule004ExpOverLinearClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_01Rule004ExpOverLinearClosedForm.body ∧
      ∀ e ∈ rubi02_01Rule004ExpOverLinearClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_01Rule004ExpOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_01Rule004ExpOverLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_01Rule004ExpOverLinearClosedForm.body) t := by
  simp [rubi02_01Rule004ExpOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ei.head, ei.dom, K.pow_neg_one,
    -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "g" = g, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨hd, hf, hg, h1⟩ := hcs
  obtain ⟨hl, hX⟩ := B.lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id e f t).const_mul g) (mul_ne_zero hg hf)
    (hF.mono fun v h => h.1.1)
  have hL := B.ln_ne _ hl h1
  have hu0 : c + d * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds.1.2
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  refine ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hA⟩, .inl hd⟩, ⟨hl, .inl hd⟩, hOff _ h.2.2⟩, ?_⟩
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ (hOff _ hF.self_of_nhds.2.2)
  have H := hG.comp t ((((hasDerivAt_const_add_const_mul_id c d t).const_mul (f * g)).mul_const (I.ln F)).mul_const
    d⁻¹)
  refine (H.const_mul _).congr_deriv ?_
  have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
      I.exp (f * g * (c + d * t) * I.ln F * d⁻¹) := by
    rw [← C.exp_add]
    congr 1
    field_simp
    ring
  rw [(hX _).2, (hX _).2, hE, ← hG']
  field_simp

theorem rubi02_01Rule004ExpOverLinearClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule004ExpOverLinearClosedForm.heads rubi02_01Rule004ExpOverLinearClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule004ExpOverLinearClosedForm.heads, Heads.expIntegralEi], fun E hE env hcs t hF =>
    rubi02_01Rule004ExpOverLinearClosedForm_result_hasDerivAt_integrand (Off := (· ≠ 0)) (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real (hE.of_single_head (by simp [rubi02_01Rule004ExpOverLinearClosedForm.heads]))) (fun _ h => h) env hcs t (by
        have K := PowerDerivativeLaws.realWithHeads E
        simp [rubi02_01Rule004ExpOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hcs hF ⊢
        obtain ⟨hd, hf, hg, h1⟩ := hcs
        obtain ⟨hl, -⟩ := (ExponentialBaseLaws.real E).lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id (env "e") (env "f") t).const_mul
          (env "g")) (mul_ne_zero hg hf) (hF.mono fun v h => h.1)
        exact hF.mono fun v h => ⟨h, ⟨hl, .inl hd⟩, by
          simp [hf, hg, hd, K.ne_zero_of_ne_zero_or_powDefined_neg_one h.2, (ExponentialBaseLaws.real E).ln_ne _ hl h1]⟩)⟩

theorem rubi02_01Rule004ExpOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule004ExpOverLinearClosedForm.heads rubi02_01Rule004ExpOverLinearClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule004ExpOverLinearClosedForm.heads, Heads.expIntegralEi], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_01Rule004ExpOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨hd, hf, hg, h1⟩ := hcs
      obtain ⟨hl, -⟩ := (ExponentialBaseLaws.complex E).lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id (env "e") (env "f") t).const_mul
        (env "g")) (mul_ne_zero hg hf) (hF.mono fun v h => h.1)
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hl h1
      exact ⟨⟨hl, .inl hd⟩, ((((HasNonzeroDerivativeNear.var t).const_mul hd).const_add (env "c")).const_mul
        (mul_ne_zero (mul_ne_zero hf hg) (mul_ne_zero hL (inv_ne_zero hd)))).congr fun v => by ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_01Rule004ExpOverLinearClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (hE.of_single_head (by simp [rubi02_01Rule004ExpOverLinearClosedForm.heads])))
      (fun _ h => h))⟩⟩

/-- RUBI 2.1 #6 -/
theorem rubi02_01Rule007LinearPowerTimesExpClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_01Rule007LinearPowerTimesExpClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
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
    simp [h3 v h.1.1, h4, h5, hA, hd, hl, hkd, h.1.1, A.ne_zero _ _ h5, A.ne_zero _ _ (h4 _).1]
  have hz := fun p => hOff _ hF.self_of_nhds.2.2 p
  have hu := K.ne_zero _ _ hF.self_of_nhds.1.1
  have H := hasDerivAt_mul_pow_neg_mul_incompleteGamma gp K A (linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).2
    (((hasDerivAt_const_add_const_mul_id c d t).const_mul (f * g * I.ln F * d⁻¹)).fun_neg) (hz (m + 1)).2
    (hz (m + 1)).1 (by rw [(linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).1]; ring)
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
    have h8 := A.ne_zero _ _ (hOff _ h.2.2 (m + -k)).1
    dsimp only
    rw [h6 _ hx, h6 _ (h7 ▸ mul_ne_zero hW hx), e2, K.pow_int, h7, mul_zpow]
    rw [h7] at h8
    have h9 := zpow_ne_zero (k + 1) hW
    have h10 := zpow_ne_zero (k + 1) hx
    generalize (-(f * g * I.ln F * d⁻¹)) ^ (k + 1) = a1 at *
    generalize (c + d * x) ^ (k + 1) = a2 at *
    field_simp

theorem rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate.heads
    rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate.heads, rubi02_01Rule007LinearPowerTimesExpClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_01Rule007LinearPowerTimesExpClosedForm_result_hasDerivAt_integrand (Off := (0 < ·)) (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate.heads, rubi02_01Rule007LinearPowerTimesExpClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rubi02_01Rule007LinearPowerTimesExpClosedForm, rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        simp [rubi02_01Rule007LinearPowerTimesExpClosedFormNondegenerate, rubi02_01Rule007LinearPowerTimesExpClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one,
          (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, -eventually_and] at hcs hF ⊢
        obtain ⟨hm, hd, hg, hf, h1, -, ⟨hl, -⟩, hn⟩ := hcs
        refine hF.mono fun v h => ⟨h, ⟨hl, .inl hd⟩, ?_⟩
        have h2 : 0 < env "c" + env "d" * v := h.1.resolve_right fun h => h.2.elim hm
        have h3 : env "f" * env "g" * (FieldInterpretation.real.withHeadInterpretation E).ln (env "F") * (env "d")⁻¹ < 0 := hn
        exact mul_neg_of_neg_of_pos h3 h2)⟩

theorem rubi02_01Rule007LinearPowerTimesExpClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_01Rule007LinearPowerTimesExpClosedForm.heads rubi02_01Rule007LinearPowerTimesExpClosedForm .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule007LinearPowerTimesExpClosedForm.heads, Heads.incompleteGamma], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_01Rule007LinearPowerTimesExpClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨-, hd, hf, hg, h1⟩ := hcs
      obtain ⟨hl, -⟩ := (ExponentialBaseLaws.complex E).lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id (env "e") (env "f") t).const_mul
        (env "g")) (mul_ne_zero hg hf) (hF.mono fun v h => h.2)
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hl h1
      exact ⟨⟨hl, .inl hd⟩, ((((HasNonzeroDerivativeNear.var t).const_mul hd).const_add (env "c")).const_mul
        (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hf hg) (mul_ne_zero hL (inv_ne_zero hd))))).congr
          fun v => by ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_01Rule007LinearPowerTimesExpClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi02_01Rule007LinearPowerTimesExpClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

end OSR.Rubi
