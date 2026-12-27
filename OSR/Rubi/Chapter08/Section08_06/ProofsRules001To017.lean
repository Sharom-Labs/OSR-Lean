module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_06.StatedRules001To025
public import OSR.Rubi.Chapter08.Section08_06.StatedRules012To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PowersOfSquares

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

The rules for `Gamma[n, a + b x]`, `LogGamma`, and `PolyGamma` with a linear argument. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ ψ : 𝕜 → 𝕜 → 𝕜} {Dₐ : 𝕜 → Set 𝕜}

/-- `I` reads `PolyGamma[n, z]` as `ψ n z`, defined for `z` in `D n`. -/
structure Section08_06.PolyGammaDerivativeLaws (I : FieldInterpretation 𝕜) (ψ : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ n z, I.ext.head ⟨"rubi1", "PolyGamma"⟩ [n, z] = ψ n z
  dom : ∀ n z, I.ext.headDefined ⟨"rubi1", "PolyGamma"⟩ [n, z] ↔ z ∈ D n
  add_one : ∀ n, ∀ z ∈ D n, z ∈ D (n + 1)
  deriv : ∀ n, ∀ z ∈ D n, HasDerivAt (ψ n) (ψ (n + 1) z) z

/-- `I` reads `LogGamma[z]` as `ψ (-1) z`, defined where `PolyGamma[-2, z]` is. -/
structure Section08_06.LogarithmGammaDerivativeLaws (I : FieldInterpretation 𝕜) (ψ : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ z, I.ext.head ⟨"rubi1", "LogGamma"⟩ [z] = ψ (-1) z
  dom : ∀ z, I.ext.headDefined ⟨"rubi1", "LogGamma"⟩ [z] ↔ z ∈ D (-2)

theorem Section08_06.PolyGammaDerivativeLaws.real {hs : List HeadSemantics} (hs' : Heads.polyGamma ∈ hs) {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real hs) :
    PolyGammaDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) realPolyGamma realPolyGammaDomain := by
  have h := hE Heads.polyGamma hs' _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.polyGamma] at h
  refine ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2, fun n z hz => ?_,
    fun n z hz => hasDerivAt_realPolyGamma hz⟩
  rcases hz with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · exact .inl ⟨⟨k + 1, by push_cast; rfl⟩, hz⟩
  · cases k with
    | zero => exact .inl ⟨⟨0, by simp⟩, fun m hm => by
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith⟩
    | succ k => exact .inr ⟨⟨k, by push_cast; ring⟩, hz⟩

theorem Section08_06.PolyGammaDerivativeLaws.complex {hs : List HeadSemantics} (hs' : Heads.polyGamma ∈ hs) {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex hs) :
    PolyGammaDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) complexPolyGamma polyGammaDomain := by
  have h := hE Heads.polyGamma hs' _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.polyGamma] at h
  exact ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2, fun n z hz => polyGammaDomain_add_one hz,
    fun n z hz => hasDerivAt_complexPolyGamma hz⟩

theorem Section08_06.LogarithmGammaDerivativeLaws.real {hs : List HeadSemantics} (hs' : Heads.logGamma ∈ hs) {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real hs) :
    LogarithmGammaDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) realPolyGamma realPolyGammaDomain := by
  have h := hE Heads.logGamma hs' _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.logGamma] at h
  refine ⟨fun z => (h [z]).1, fun z => (h [z]).2.trans ⟨fun hz => .inr ⟨⟨1, by norm_num⟩, hz⟩, ?_⟩⟩
  rintro (⟨⟨k, hk⟩, -⟩ | ⟨-, hz⟩)
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  · exact hz

theorem Section08_06.LogarithmGammaDerivativeLaws.complex {hs : List HeadSemantics} (hs' : Heads.logGamma ∈ hs) {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex hs) :
    LogarithmGammaDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) complexPolyGamma polyGammaDomain := by
  have h := hE Heads.logGamma hs' _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.logGamma] at h
  refine ⟨fun z => (h [z]).1, fun z => (h [z]).2.trans ⟨fun hz => .inr ⟨⟨1, by norm_num⟩, hz⟩, ?_⟩⟩
  rintro (⟨⟨k, hk⟩, -⟩ | ⟨-, hz⟩)
  · have h1 := congrArg Complex.re hk
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    simp at h1
    linarith
  · exact hz

theorem Section08_06.incompleteGamma_deriv_real (a z : ℝ) (hz : z ∈ realIncompleteGammaDomain a) :
    ∃ g', HasDerivAt (realIncompleteGamma a) g' z ∧ HasDerivAt (realIncompleteGamma (a + 1)) (g' * z) z := by
  refine ⟨_, hasDerivAt_realIncompleteGamma hz, (hasDerivAt_realIncompleteGamma (realIncompleteGammaDomain_add_one hz)).congr_deriv ?_⟩
  have e : z ^ a = z ^ (a - 1) * z := by
    rcases hz with hz | ⟨n, rfl⟩
    · rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
    · rw [add_sub_cancel_right, Real.rpow_natCast, ← pow_succ]
      exact_mod_cast Real.rpow_natCast z (n + 1)
  rw [add_sub_cancel_right, e]
  ring

theorem Section08_06.incompleteGamma_deriv_complex (a z : ℂ) (hz : z ∈ incompleteGammaDomain a) :
    ∃ g', HasDerivAt (complexIncompleteGamma a) g' z ∧ HasDerivAt (complexIncompleteGamma (a + 1)) (g' * z) z := by
  refine ⟨_, hasDerivAt_complexIncompleteGamma hz, (hasDerivAt_complexIncompleteGamma (incompleteGammaDomain_add_one hz)).congr_deriv ?_⟩
  have e : z ^ a = z ^ (a - 1) * z := by
    rcases hz with hz | ⟨n, rfl⟩
    · conv_lhs => rw [← sub_add_cancel a 1, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz),
          Complex.cpow_one]
    · rw [add_sub_cancel_right, Complex.cpow_natCast, ← pow_succ]
      exact_mod_cast Complex.cpow_natCast z (n + 1)
  rw [add_sub_cancel_right, e]
  ring

theorem rubi08_06Rule001IncompleteGammaClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ Dₐ)
    (hd : ∀ a, ∀ z ∈ Dₐ a, ∃ g', HasDerivAt (Γ a) g' z ∧ HasDerivAt (Γ (a + 1)) (g' * z) z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule001IncompleteGammaClosedForm.conditions rubi08_06Rule001IncompleteGammaClosedForm.body rubi08_06Rule001IncompleteGammaClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_06Rule001IncompleteGammaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b at *
  have hD1 : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ (n + 1) := hF.mono fun v => gc.add_one n _
  refine ⟨by tauto, ?_⟩
  obtain ⟨g', hg, hg1⟩ := hd _ _ hF.self_of_nhds
  have hl := hasDerivAt_const_add_const_mul_id a b t
  have H := ((hl.fun_mul (hg.comp t hl)).mul_const b⁻¹).fun_add ((hg1.comp t hl).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  simp only [Function.comp]
  field_simp
  ring

theorem rubi08_06Rule012LogGammaClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (pc : Section08_06.PolyGammaDerivativeLaws I ψ Dₐ) (lg : Section08_06.LogarithmGammaDerivativeLaws I ψ Dₐ) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_06Rule012LogGammaClosedForm.conditions rubi08_06Rule012LogGammaClosedForm.body rubi08_06Rule012LogGammaClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_06Rule012LogGammaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pc.head, pc.dom, lg.head, lg.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  have H := ((pc.deriv _ _ hF.self_of_nhds).comp t (hasDerivAt_const_add_const_mul_id a b t)).mul_const b⁻¹
  refine H.congr_deriv ?_
  rw [show (-2 : 𝕜) + 1 = -1 by norm_num]
  field_simp

theorem rubi08_06Rule013LinearPowerTimesLogGammaReduction_holds_of_laws (K : PowerDerivativeLaws I P) (pc : Section08_06.PolyGammaDerivativeLaws I ψ Dₐ) (lg : Section08_06.LogarithmGammaDerivativeLaws I ψ Dₐ) :
    ReductionHoldsForAllExponents I P "x" rubi08_06Rule013LinearPowerTimesLogGammaReduction.conditions rubi08_06Rule013LinearPowerTimesLogGammaReduction.body
      rubi08_06Rule013LinearPowerTimesLogGammaReduction.result rubi08_06Rule013LinearPowerTimesLogGammaReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_06Rule013LinearPowerTimesLogGammaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pc.head, pc.dom, lg.head,
    lg.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ (-2) := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  obtain ⟨-, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := (pc.deriv _ _ hD.self_of_nhds).comp t (hasDerivAt_const_add_const_mul_id a b t)
  rw [show (-2 : 𝕜) + 1 = -1 by norm_num] at hG
  have H := ((hP.fun_mul hG).mul_const b⁻¹).fun_add (hΦ.const_mul (-d * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  simp only [Function.comp]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_06Rule017LinearPowerTimesPolygammaReduction_holds_of_laws (K : PowerDerivativeLaws I P) (pc : Section08_06.PolyGammaDerivativeLaws I ψ Dₐ)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_06Rule017LinearPowerTimesPolygammaReduction.conditions rubi08_06Rule017LinearPowerTimesPolygammaReduction.body
      rubi08_06Rule017LinearPowerTimesPolygammaReduction.result rubi08_06Rule017LinearPowerTimesPolygammaReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_06Rule017LinearPowerTimesPolygammaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pc.head, pc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hm := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ n := by tauto
  have hD1 : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ (n + 1) := hD.mono fun v => pc.add_one n _
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  obtain ⟨-, hP⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := (pc.deriv _ _ hD.self_of_nhds).comp t (hasDerivAt_const_add_const_mul_id a b t)
  have H := ((hP.fun_mul hG).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (hΦ.const_mul (-b * ((m + 1)⁻¹ * d⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  simp only [Function.comp]
  have hd : d ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_06Rule001IncompleteGammaClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule001IncompleteGammaClosedForm.heads rubi08_06Rule001IncompleteGammaClosedForm .real :=
  ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_real, fun E hE => rubi08_06Rule001IncompleteGammaClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_06.IncompleteGammaDerivativeLaws.real hE)
    Section08_06.incompleteGamma_deriv_real⟩

theorem rubi08_06Rule012LogGammaClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule012LogGammaClosedForm.heads rubi08_06Rule012LogGammaClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule012LogGammaClosedForm.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rubi08_06Rule012LogGammaClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (by simp [rubi08_06Rule012LogGammaClosedForm.heads]) hE) (.real (by simp [rubi08_06Rule012LogGammaClosedForm.heads]) hE)⟩

theorem rubi08_06Rule013LinearPowerTimesLogGammaReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads rubi08_06Rule013LinearPowerTimesLogGammaReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rubi08_06Rule013LinearPowerTimesLogGammaReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE) (.real (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE)⟩

theorem rubi08_06Rule017LinearPowerTimesPolygammaReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule017LinearPowerTimesPolygammaReduction.heads rubi08_06Rule017LinearPowerTimesPolygammaReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule017LinearPowerTimesPolygammaReduction.heads, Heads.polyGamma], fun E hE =>
    rubi08_06Rule017LinearPowerTimesPolygammaReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (by simp [rubi08_06Rule017LinearPowerTimesPolygammaReduction.heads]) hE) (fun _ => add_one_ne_zero_of_lt_neg_one_real)⟩

theorem rubi08_06Rule001IncompleteGammaClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule001IncompleteGammaClosedForm.heads rubi08_06Rule001IncompleteGammaClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_complex, fun E hE => rubi08_06Rule001IncompleteGammaClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_06.IncompleteGammaDerivativeLaws.complex hE)
    Section08_06.incompleteGamma_deriv_complex⟩

theorem rubi08_06Rule012LogGammaClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule012LogGammaClosedForm.heads rubi08_06Rule012LogGammaClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule012LogGammaClosedForm.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rubi08_06Rule012LogGammaClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (by simp [rubi08_06Rule012LogGammaClosedForm.heads]) hE) (.complex (by simp [rubi08_06Rule012LogGammaClosedForm.heads]) hE)⟩

theorem rubi08_06Rule013LinearPowerTimesLogGammaReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads rubi08_06Rule013LinearPowerTimesLogGammaReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rubi08_06Rule013LinearPowerTimesLogGammaReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE) (.complex (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE)⟩

theorem rubi08_06Rule017LinearPowerTimesPolygammaReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule017LinearPowerTimesPolygammaReduction.heads rubi08_06Rule017LinearPowerTimesPolygammaReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule017LinearPowerTimesPolygammaReduction.heads, Heads.polyGamma], fun E hE =>
    rubi08_06Rule017LinearPowerTimesPolygammaReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (by simp [rubi08_06Rule017LinearPowerTimesPolygammaReduction.heads]) hE) (fun _ => add_one_ne_zero_of_lt_neg_one_complex)⟩

end

end OSR.Rubi
