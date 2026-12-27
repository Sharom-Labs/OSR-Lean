module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.StatedRules002To006
public import OSR.Toolkit.IncompleteGammaSeries
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`),
`HypergeometricPFQ` (`PFQCalc`) and the series of the incomplete gamma function (`IncompleteGammaSeriesLaws`). -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {Γ : 𝕜 → 𝕜 → 𝕜} {g : 𝕜 → 𝕜} {γ : 𝕜} {D : Set 𝕜}

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rubi08_06Rule002IncompleteGammaOverXClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi08_06Rule002IncompleteGammaOverXClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_06Rule002IncompleteGammaOverXClosedForm.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_06Rule002IncompleteGammaOverXClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi08_06Rule002IncompleteGammaOverXClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi08_06Rule002IncompleteGammaOverXClosedForm.body) t := by
  simp [rubi08_06Rule002IncompleteGammaOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h, hγ, hγ', hc.head3, hc.dom3,
    K.pow_neg_one, K.pow_two, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  generalize env "b" = b at *
  simp only [h' 0 _ fun n h => n.cast_add_one_ne_zero h.symm] at hF
  refine ⟨⟨hD.mono gs.dom, hF.1.mono fun v hv => gs.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.hasDerivAt_antiderivative_incompleteGamma_zero_div b γ (gs.ne_zero _ hD.self_of_nhds) hcs
    (gs.ln _ hD.self_of_nhds) (gs.ln _ hbt)
  rw [← gs.zero _ hbt] at h
  exact h

theorem rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.conditions rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.body rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.gt (.var "b") (.int 0)) (by simp [rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate])
  refine rubi08_06Rule002IncompleteGammaOverXClosedForm_result_hasDerivAt_integrand K hc gs hγ hγ' h h' env t
    (fun c hc => hcs c (by
      simp only [rubi08_06Rule002IncompleteGammaOverXClosedForm, rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF
  generalize env "b" = b at *
  simp only [h' 0 _ fun n h => n.cast_add_one_ne_zero h.symm] at hF
  exact hF.1.mono fun v hv => (gs.pos _ v hpos hv).2

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rubi08_06Rule006IncompleteGammaOverXClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi08_06Rule006IncompleteGammaOverXClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_06Rule006IncompleteGammaOverXClosedForm.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_06Rule006IncompleteGammaOverXClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi08_06Rule006IncompleteGammaOverXClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi08_06Rule006IncompleteGammaOverXClosedForm.body) t := by
  simp [rubi08_06Rule006IncompleteGammaOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h, hg, hg', hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "b" = b, env "n" = n at *
  obtain ⟨hn, hb⟩ := hcs
  have hn := ne_intCast_of_toInt_ne_some hn
  have hn1 : ∀ m : ℕ, n ≠ m + 1 := fun m => by exact_mod_cast hn (m + 1)
  have hn2 : ∀ m : ℕ, n ≠ -m := fun m => by exact_mod_cast hn (-m)
  have hn0 : n ≠ 0 := by simpa using hn2 0
  simp only [h' n _ hn1] at hF
  refine ⟨⟨⟨hn2, hD.mono gs.dom⟩, ⟨hF.1.mono fun v hv => gs.pow _ _ hv, .inl hn0⟩, fun m => ?_⟩, ?_⟩
  · rw [add_comm]; exact add_one_ne_neg_natCast hn2 m
  have hbt := hF.1.self_of_nhds
  have ht := gs.ne_zero _ hD.self_of_nhds
  have H := ((gs.ln _ hD.self_of_nhds).const_mul (g n)).fun_sub
    ((hasDerivAt_pow_mul_hypergeometric_equal_parameters K hc.toPFQLaws (b := b) hn2 (gs.pow n _ hbt)).const_mul (n ^ 2)⁻¹)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons, add_comm (1 : 𝕜) n]; ring)
  rw [gs.eq n hn2 _ hbt]
  generalize F {n} {n + 1} (-(b * t)) = M
  field_simp

theorem rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.conditions rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.body rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.gt (.var "b") (.int 0)) (by simp [rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate])
  refine rubi08_06Rule006IncompleteGammaOverXClosedForm_result_hasDerivAt_integrand K hc gs hg hg' h h' env t
    (fun c hc => hcs c (by
      simp only [rubi08_06Rule006IncompleteGammaOverXClosedForm, rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF
  generalize env "b" = b, env "n" = n at *
  obtain ⟨hn, hb, -⟩ := hcs
  have hn := ne_intCast_of_toInt_ne_some hn
  have hn1 : ∀ m : ℕ, n ≠ m + 1 := fun m => by exact_mod_cast hn (m + 1)
  have hn2 : ∀ m : ℕ, n ≠ -m := fun m => by exact_mod_cast hn (-m)
  have hn0 : n ≠ 0 := by simpa using hn2 0
  simp only [h' n _ hn1] at hF
  exact hF.1.mono fun v hv => (gs.pos _ v hpos hv).2

theorem Section08_06.allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real rubi08_06Rule002IncompleteGammaOverXClosedForm.heads ∧
    AllHeadsHaveMeaning HeadSemantics.real rubi08_06Rule006IncompleteGammaOverXClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_06Rule002IncompleteGammaOverXClosedForm.heads, rubi08_06Rule006IncompleteGammaOverXClosedForm.heads, Heads.incompleteGamma, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem Section08_06.allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex rubi08_06Rule002IncompleteGammaOverXClosedForm.heads ∧
    AllHeadsHaveMeaning HeadSemantics.complex rubi08_06Rule006IncompleteGammaOverXClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_06Rule002IncompleteGammaOverXClosedForm.heads, rubi08_06Rule006IncompleteGammaOverXClosedForm.heads, Heads.incompleteGamma, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.heads rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate .real := by
  refine ⟨Section08_06.allHeadsHaveMeaning_real.1, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma, Heads.eulerGamma] at h hg
  exact rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (.tail _ (.head _)) hE) (.real E) (hg []).1
    ((hg []).2.2 rfl) (fun a z => (h [a, z]).1) fun a z ha => (h [a, z]).2.trans (mem_realIncompleteGammaDomain_iff_pos ha)

theorem rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.heads rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate .real := by
  refine ⟨Section08_06.allHeadsHaveMeaning_real.2, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma, Heads.gamma] at h hg
  exact rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (.tail _ (.tail _ (.head _))) hE) (.real E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun a z => (h [a, z]).1)
    fun a z ha => (h [a, z]).2.trans (mem_realIncompleteGammaDomain_iff_pos ha)

theorem rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.heads rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_06.allHeadsHaveMeaning_complex.1, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma, Heads.eulerGamma] at h hg
  exact rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun a z => (h [a, z]).1) fun a z ha => (h [a, z]).2.trans (incompleteGammaDomain_iff ha)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rubi08_06Rule002IncompleteGammaOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule002IncompleteGammaOverXClosedForm.heads rubi08_06Rule002IncompleteGammaOverXClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi08_06Rule002IncompleteGammaOverXClosedForm]) Section08_06.allHeadsHaveMeaning_complex.1
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.incompleteGamma (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma, Heads.eulerGamma] at h hg
  refine rubi08_06Rule002IncompleteGammaOverXClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun a z => (h [a, z]).1) (fun a z ha => (h [a, z]).2.trans (incompleteGammaDomain_iff ha)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalWithPowers, rubi08_06Rule002IncompleteGammaOverXClosedForm] using hv (.var "x") (by simp [rubi08_06Rule002IncompleteGammaOverXClosedForm])

theorem rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.heads rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_06.allHeadsHaveMeaning_complex.2, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma, Heads.gamma] at h hg
  exact rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun a z => (h [a, z]).1)
    fun a z ha => (h [a, z]).2.trans (incompleteGammaDomain_iff ha)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rubi08_06Rule006IncompleteGammaOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule006IncompleteGammaOverXClosedForm.heads rubi08_06Rule006IncompleteGammaOverXClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi08_06Rule006IncompleteGammaOverXClosedForm]) Section08_06.allHeadsHaveMeaning_complex.2
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma, Heads.gamma] at h hg
  refine rubi08_06Rule006IncompleteGammaOverXClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun a z => (h [a, z]).1)
    (fun a z ha => (h [a, z]).2.trans (incompleteGammaDomain_iff ha)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalWithPowers, rubi08_06Rule006IncompleteGammaOverXClosedForm] using hv (.var "x") (by simp [rubi08_06Rule006IncompleteGammaOverXClosedForm])

end

end OSR.Rubi
