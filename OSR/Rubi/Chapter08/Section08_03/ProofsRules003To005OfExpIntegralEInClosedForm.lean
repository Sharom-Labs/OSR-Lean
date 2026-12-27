module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.StatedRules003To005
public import OSR.Toolkit.IncompleteGammaSeries
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`),
`HypergeometricPFQ` (`PFQCalc`) and the series of the incomplete gamma function (`IncompleteGammaSeriesLaws`). -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {Γ : 𝕜 → 𝕜 → 𝕜} {g : 𝕜 → 𝕜} {γ : 𝕜} {D : Set 𝕜}

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rubi08_03Rule003ExpIntegralEOverXClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi08_03Rule003ExpIntegralEOverXClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_03Rule003ExpIntegralEOverXClosedForm.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_03Rule003ExpIntegralEOverXClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi08_03Rule003ExpIntegralEOverXClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi08_03Rule003ExpIntegralEOverXClosedForm.body) t := by
  simp [rubi08_03Rule003ExpIntegralEOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h, hγ, hγ', hc.head3, hc.dom3,
    K.pow_neg_one, K.pow_two, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  generalize env "b" = b at *
  simp only [h' 1 _ one_ne_neg_natCast] at hF
  refine ⟨⟨hD.mono gs.dom, hF.1.mono fun v hv => gs.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.hasDerivAt_antiderivative_incompleteGamma_zero_div b γ (gs.ne_zero _ hD.self_of_nhds) hcs
    (gs.ln _ hD.self_of_nhds) (gs.ln _ hbt)
  have h0 : P.pow (b * t) 0 = 1 := by simpa using K.pow_int (b * t) 0
  rw [← gs.zero _ hbt] at h
  rw [h0, one_mul]
  exact h

theorem rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.conditions rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.body rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.gt (.var "b") (.int 0)) (by simp [rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate])
  refine rubi08_03Rule003ExpIntegralEOverXClosedForm_result_hasDerivAt_integrand K hc gs hγ hγ' h h' env t
    (fun c hc => hcs c (by
      simp only [rubi08_03Rule003ExpIntegralEOverXClosedForm, rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF
  generalize env "b" = b at *
  simp only [h' 1 _ one_ne_neg_natCast] at hF
  exact hF.1.mono fun v hv => (gs.pos _ v hpos hv).2

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.body) t := by
  simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h, hg, hg', hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "b" = b, env "n" = n, env "m" = m, env "d" = d at *
  obtain ⟨hmn, hm, hd, hb⟩ := hcs
  obtain rfl : n = -m := (neg_eq_of_add_eq_zero_right hmn).symm
  have hm := ne_intCast_of_toInt_ne_some hm
  have hm1 : ∀ k : ℕ, -m ≠ -k := fun k h => hm k (by simpa using h)
  have hm2 : ∀ k : ℕ, m + 1 ≠ -k := fun k h => hm (-k - 1) (by
    push_cast; linear_combination h)
  have hm3 : m + 1 ≠ 0 := by simpa using hm2 0
  have e2 : m + 1 + 1 = m + 2 := by ring
  have hm4 := add_one_ne_neg_natCast hm2
  rw [e2] at hm4
  simp only [h' (-m) _ hm1] at hF
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (d * v) (m + 1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  refine ⟨⟨⟨⟨⟨hF.1, hm2⟩, hD.mono gs.dom⟩, hF.2.mono fun v hv => gs.pow _ _ hv,
    hF.2.mono fun v hv => .inl ⟨hb, (gs.pow_neg m _ hv).1⟩⟩, ⟨hp, hm4⟩, .inl ⟨hd, hm3⟩⟩, ?_⟩
  have hbt := hF.2.self_of_nhds
  have ht := gs.ne_zero _ hD.self_of_nhds
  have hb0 := gs.ne_zero _ hbt
  have hdt := K.ne_zero _ _ hF.1.self_of_nhds
  have H1 := ((K.hasDerivAt_comp_div hF.1.self_of_nhds ((hasDerivAt_id' t).const_mul d)).fun_mul
    (gs.ln _ hD.self_of_nhds)).fun_mul ((K.hasDerivAt_comp_div (gs.pow m _ hbt)
      ((hasDerivAt_id' t).const_mul b)).fun_inv (gs.pow_neg m _ hbt).1)
  have H := (H1.const_mul (g (m + 1) * b⁻¹)).fun_sub
    ((hasDerivAt_pow_mul_hypergeometric_equal_parameters K hc.toPFQLaws (b := b) hm2 hp.self_of_nhds).const_mul
      (((m + 1) ^ 2)⁻¹ * d⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons, e2]; ring)
  have p1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int (d * t) m 1 hdt
  have p2 : P.pow (b * t) (m + 1) = P.pow (b * t) m * (b * t) := by
    simpa using K.pow_add_int (b * t) m 1 hb0
  have p3 : P.pow (b * t) (-m - 1) = (P.pow (b * t) m)⁻¹ * (b * t)⁻¹ := by
    have := K.pow_add_int (b * t) (-m) (-1) hb0
    rw [(gs.pow_neg m _ hbt).2] at this
    simpa [sub_eq_add_neg] using this
  rw [show 1 - -m = m + 1 by ring, gs.eq _ hm2 _ hbt, p1, p2, p3]
  have hq := (gs.pow_neg m _ hbt).1
  generalize F {m + 1} {m + 1 + 1} (-(b * t)) = M
  generalize P.pow (b * t) m = q at *
  generalize P.pow (d * t) m = r at *
  generalize I.ln t = l
  field_simp
  ring

theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F) (gs : IncompleteGammaSeriesLaws I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.conditions rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.body rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.gt (.var "b") (.int 0)) (by simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate])
  refine rubi08_03Rule005XPowerTimesExpIntegralEClosedForm_result_hasDerivAt_integrand K hc gs hg hg' h h' env t
    (fun c hc => hcs c (by
      simp only [rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at hcs hF
  generalize env "b" = b, env "n" = n, env "m" = m, env "d" = d at *
  obtain ⟨hmn, hm, hd, hb, -⟩ := hcs
  obtain rfl : n = -m := (neg_eq_of_add_eq_zero_right hmn).symm
  have hm := ne_intCast_of_toInt_ne_some hm
  have hm1 : ∀ k : ℕ, -m ≠ -k := fun k h => hm k (by simpa using h)
  have hm2 : ∀ k : ℕ, m + 1 ≠ -k := fun k h => hm (-k - 1) (by
    push_cast; linear_combination h)
  have hm3 : m + 1 ≠ 0 := by simpa using hm2 0
  have e2 : m + 1 + 1 = m + 2 := by ring
  have hm4 := add_one_ne_neg_natCast hm2
  rw [e2] at hm4
  simp only [h' (-m) _ hm1] at hF
  exact hF.2.mono fun v hv => (gs.pos _ v hpos hv).2

theorem Section08_03.allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real rubi08_03Rule003ExpIntegralEOverXClosedForm.heads ∧
    AllHeadsHaveMeaning HeadSemantics.real rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_03Rule003ExpIntegralEOverXClosedForm.heads, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads, Heads.expIntegralE, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem Section08_03.allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex rubi08_03Rule003ExpIntegralEOverXClosedForm.heads ∧
    AllHeadsHaveMeaning HeadSemantics.complex rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_03Rule003ExpIntegralEOverXClosedForm.heads, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads, Heads.expIntegralE, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem Section08_03.expIntegralEDomain_iff_real {n z : ℝ} (hn : ∀ m : ℕ, n ≠ -m) :
    z ∈ Heads.realExpIntegralEDomain n ↔ z ∈ Set.Ioi 0 :=
  or_iff_left fun ⟨_, m, hm⟩ => hn m hm

theorem rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.heads rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate .real := by
  refine ⟨Section08_03.allHeadsHaveMeaning_real.1, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE, Heads.eulerGamma] at h hg
  exact rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (.tail _ (.head _)) hE) (.real E) (hg []).1
    ((hg []).2.2 rfl) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (Section08_03.expIntegralEDomain_iff_real hn)

theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.heads rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate .real := by
  refine ⟨Section08_03.allHeadsHaveMeaning_real.2, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE, Heads.gamma] at h hg
  exact rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (.tail _ (.tail _ (.head _))) hE) (.real E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (Section08_03.expIntegralEDomain_iff_real hn)

theorem Section08_03.expIntegralEDomain_iff_complex {n z : ℂ} (hn : ∀ m : ℕ, n ≠ -m) :
    z ∈ Heads.expIntegralEDomain n ↔ z ∈ Complex.slitPlane :=
  or_iff_left fun ⟨_, m, hm⟩ => hn m hm

theorem rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.heads rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_03.allHeadsHaveMeaning_complex.1, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE, Heads.eulerGamma] at h hg
  exact rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (Section08_03.expIntegralEDomain_iff_complex hn)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rubi08_03Rule003ExpIntegralEOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule003ExpIntegralEOverXClosedForm.heads rubi08_03Rule003ExpIntegralEOverXClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi08_03Rule003ExpIntegralEOverXClosedForm]) Section08_03.allHeadsHaveMeaning_complex.1
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.expIntegralE (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE, Heads.eulerGamma] at h hg
  refine rubi08_03Rule003ExpIntegralEOverXClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun n z => (h [n, z]).1)
    (fun n z hn => (h [n, z]).2.trans (Section08_03.expIntegralEDomain_iff_complex hn)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalWithPowers, rubi08_03Rule003ExpIntegralEOverXClosedForm] using hv (.var "x") (by simp [rubi08_03Rule003ExpIntegralEOverXClosedForm])

theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.heads rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_03.allHeadsHaveMeaning_complex.2, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE, Heads.gamma] at h hg
  exact rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (Section08_03.expIntegralEDomain_iff_complex hn)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads rubi08_03Rule005XPowerTimesExpIntegralEClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedForm]) Section08_03.allHeadsHaveMeaning_complex.2
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE, Heads.gamma] at h hg
  refine rubi08_03Rule005XPowerTimesExpIntegralEClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun n z => (h [n, z]).1)
    (fun n z hn => (h [n, z]).2.trans (Section08_03.expIntegralEDomain_iff_complex hn)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalWithPowers, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm] using hv (.var "x") (by simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedForm])

end

end OSR.Rubi
