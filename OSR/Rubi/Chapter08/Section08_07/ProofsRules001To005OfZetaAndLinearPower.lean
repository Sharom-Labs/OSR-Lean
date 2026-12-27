module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter08.Section08_07.StatedRules001To005
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.PowersOfSquares

@[expose] public section
noncomputable section

/-! # Rubi section 8.7: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
Hurwitz zeta function (`ZetaDerivativeLaws`); the statements over ℝ and over ℂ are its instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Z : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

/-- `I` reads `Zeta[s, z]` as `Z s z`, defined for `s ≠ 1` and `z ∈ D`. -/
structure Section08_07.ZetaDerivativeLaws (I : FieldInterpretation 𝕜) (Z : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ s z, I.ext.head ⟨"rubi1", "Zeta"⟩ [s, z] = Z s z
  dom : ∀ s z, I.ext.headDefined ⟨"rubi1", "Zeta"⟩ [s, z] ↔ s ≠ 1 ∧ z ∈ D
  deriv : ∀ s, s ≠ 0 → s ≠ 1 → ∀ z ∈ D, HasDerivAt (Z s) (-s * Z (s + 1) z) z

/-- `I` reads `PolyGamma[1, z]` as `Z 2 z` for `z ∈ D`. -/
structure Section08_07.TrigammaDerivativeLaws (I : FieldInterpretation 𝕜) (Z : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ z ∈ D, I.ext.head ⟨"rubi1", "PolyGamma"⟩ [1, z] = Z 2 z
  dom : ∀ z ∈ D, I.ext.headDefined ⟨"rubi1", "PolyGamma"⟩ [1, z]

theorem Section08_07.allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.hurwitzZeta] := by simp [AllHeadsHaveMeaning, Heads.hurwitzZeta]

theorem Section08_07.allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.hurwitzZeta] := by simp [AllHeadsHaveMeaning, Heads.hurwitzZeta]

theorem Section08_07.polyGamma_zeta_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.polyGamma, Heads.hurwitzZeta] := by
  simp [AllHeadsHaveMeaning, Heads.hurwitzZeta, Heads.polyGamma]

theorem Section08_07.allHeadsHaveMeaning_polyGamma_zeta_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.polyGamma, Heads.hurwitzZeta] := by
  simp [AllHeadsHaveMeaning, Heads.hurwitzZeta, Heads.polyGamma]

theorem Section08_07.ZetaDerivativeLaws.real {E : HeadInterpretation ℝ} {hs : List HeadSemantics} (hE : E.Admits HeadSemantics.real hs)
    (hz : Heads.hurwitzZeta ∈ hs) : ZetaDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) realHurwitzZeta (Set.Ioi 0) := by
  have h := hE Heads.hurwitzZeta hz _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.hurwitzZeta] at h
  exact ⟨fun s z => (h [s, z]).1, fun s z => (h [s, z]).2,
    fun s h0 h1 z hz => hasDerivAt_realHurwitzZeta h0 h1 hz⟩

theorem Section08_07.ZetaDerivativeLaws.complex {E : HeadInterpretation ℂ} {hs : List HeadSemantics} (hE : E.Admits HeadSemantics.complex hs)
    (hz : Heads.hurwitzZeta ∈ hs) : ZetaDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) hurwitzZetaContinuation {z | 0 < z.re} := by
  have h := hE Heads.hurwitzZeta hz _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.hurwitzZeta] at h
  exact ⟨fun s z => (h [s, z]).1, fun s z => (h [s, z]).2,
    fun s h0 h1 z hz => hasDerivAt_hurwitz h0 h1 hz⟩

theorem Section08_07.TrigammaDerivativeLaws.real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.polyGamma, Heads.hurwitzZeta]) :
    TrigammaDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) realHurwitzZeta (Set.Ioi 0) := by
  have h := hE Heads.polyGamma (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.polyGamma] at h
  refine ⟨fun z hz => (h [1, z]).1.trans (realHurwitzZeta_two hz).symm, fun z hz => (h [1, z]).2.2 ?_⟩
  refine .inl ⟨⟨1, by simp⟩, fun m hm => ?_⟩
  have hz' : 0 < z := hz
  linarith [m.cast_nonneg (α := ℝ)]

theorem Section08_07.TrigammaDerivativeLaws.complex {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.polyGamma, Heads.hurwitzZeta]) :
    TrigammaDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) hurwitzZetaContinuation {z | 0 < z.re} := by
  have h := hE Heads.polyGamma (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.polyGamma] at h
  exact ⟨fun z hz => (h [1, z]).1.trans (hurwitzZetaContinuation_two hz).symm, fun z hz => (h [1, z]).2.2
    (.inl ⟨⟨1, by simp⟩, slitPlane_subset_gammaRegular (.inl hz)⟩)⟩

/-- The derivative of `Zeta[s, a + b x]`. -/
theorem Section08_07.ZetaDerivativeLaws.comp (zc : ZetaDerivativeLaws I Z D) {s a b t : 𝕜} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (ht : a + b * t ∈ D) :
    HasDerivAt (fun v => Z s (a + b * v)) (-s * Z (s + 1) (a + b * t) * b) t := by
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  exact (zc.deriv s h0 h1 _ ht).comp t hf

/-- The derivative of `(c + d x)^m`. -/
theorem Section08_07.hasDerivAt_pow_linear (K : PowerDerivativeLaws I P) {c d m t : 𝕜} (h : P.powDefined (c + d * t) m) :
    HasDerivAt (fun v => P.pow (c + d * v) m) (m * P.pow (c + d * t) (m - 1) * d) t := by
  have hf : HasDerivAt (fun v => c + d * v) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add c
  exact (K.deriv _ m h).comp t hf

theorem rubi08_07Rule001ZetaRewriting_holds_of_laws (zc : Section08_07.ZetaDerivativeLaws I Z D) (tc : Section08_07.TrigammaDerivativeLaws I Z D) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule001ZetaRewriting.conditions rubi08_07Rule001ZetaRewriting.body rubi08_07Rule001ZetaRewriting.result rubi08_07Rule001ZetaRewriting.integrals := by
  intro env hcs t hF
  simp [rubi08_07Rule001ZetaRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head, zc.dom] at hcs hF ⊢
  have hD := hF.2.self_of_nhds
  rw [tc.head _ hD]
  exact ⟨hF.2.mono fun v hv => tc.dom _ hv, fun Φ hΦ => hΦ⟩

theorem rubi08_07Rule001ZetaRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule001ZetaRewriting.heads rubi08_07Rule001ZetaRewriting .real :=
  ⟨Section08_07.polyGamma_zeta_allHeadsHaveMeaning_real, fun _ hE => rubi08_07Rule001ZetaRewriting_holds_of_laws (Section08_07.ZetaDerivativeLaws.real hE (.tail _ (.head _))) (Section08_07.TrigammaDerivativeLaws.real hE)⟩

theorem rubi08_07Rule001ZetaRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule001ZetaRewriting.heads rubi08_07Rule001ZetaRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_polyGamma_zeta_complex, fun _ hE =>
    rubi08_07Rule001ZetaRewriting_holds_of_laws (Section08_07.ZetaDerivativeLaws.complex hE (.tail _ (.head _))) (Section08_07.TrigammaDerivativeLaws.complex hE)⟩

theorem rubi08_07Rule002ZetaClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (zc : Section08_07.ZetaDerivativeLaws I Z D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_07Rule002ZetaClosedForm.conditions rubi08_07Rule002ZetaClosedForm.body rubi08_07Rule002ZetaClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_07Rule002ZetaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, zc.head, zc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "s" = s at *
  obtain ⟨hs1, hs2, hb⟩ := hcs
  have h0 : s + -1 ≠ 0 := fun h => hs1 (by linear_combination h)
  have h1 : s + -1 ≠ 1 := fun h => hs2 (by linear_combination h)
  refine ⟨by tauto, ?_⟩
  have H := ((zc.comp h0 h1 hF.2.self_of_nhds).fun_neg).mul_const (b * (s + -1))⁻¹
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [neg_add_cancel_right]
  field_simp

theorem rubi08_07Rule002ZetaClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule002ZetaClosedForm.heads rubi08_07Rule002ZetaClosedForm .real :=
  ⟨Section08_07.allHeadsHaveMeaning_real, fun E hE => rubi08_07Rule002ZetaClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_07.ZetaDerivativeLaws.real hE (.head _))⟩

theorem rubi08_07Rule002ZetaClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule002ZetaClosedForm.heads rubi08_07Rule002ZetaClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_complex, fun E hE =>
    rubi08_07Rule002ZetaClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_07.ZetaDerivativeLaws.complex hE (.head _))⟩

theorem rubi08_07Rule003LinearPowerTimesZetaRewriting_holds_of_laws (zc : Section08_07.ZetaDerivativeLaws I Z D) (tc : Section08_07.TrigammaDerivativeLaws I Z D) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule003LinearPowerTimesZetaRewriting.conditions rubi08_07Rule003LinearPowerTimesZetaRewriting.body rubi08_07Rule003LinearPowerTimesZetaRewriting.result rubi08_07Rule003LinearPowerTimesZetaRewriting.integrals := by
  intro env hcs t hF
  simp [rubi08_07Rule003LinearPowerTimesZetaRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head, zc.dom] at hcs hF ⊢
  have hD := hF.2.2.self_of_nhds
  rw [tc.head _ hD]
  exact ⟨⟨hF.1, hF.2.2.mono fun v hv => tc.dom _ hv⟩, fun Φ hΦ => hΦ⟩

theorem rubi08_07Rule003LinearPowerTimesZetaRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule003LinearPowerTimesZetaRewriting.heads rubi08_07Rule003LinearPowerTimesZetaRewriting .real :=
  ⟨Section08_07.polyGamma_zeta_allHeadsHaveMeaning_real, fun _ hE => rubi08_07Rule003LinearPowerTimesZetaRewriting_holds_of_laws (Section08_07.ZetaDerivativeLaws.real hE (.tail _ (.head _))) (Section08_07.TrigammaDerivativeLaws.real hE)⟩

theorem rubi08_07Rule003LinearPowerTimesZetaRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule003LinearPowerTimesZetaRewriting.heads rubi08_07Rule003LinearPowerTimesZetaRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_polyGamma_zeta_complex, fun _ hE =>
    rubi08_07Rule003LinearPowerTimesZetaRewriting_holds_of_laws (Section08_07.ZetaDerivativeLaws.complex hE (.tail _ (.head _))) (Section08_07.TrigammaDerivativeLaws.complex hE)⟩

theorem rubi08_07Rule004LinearPowerTimesZetaReduction_holds_of_laws (K : PowerDerivativeLaws I P) (zc : Section08_07.ZetaDerivativeLaws I Z D) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule004LinearPowerTimesZetaReduction.conditions rubi08_07Rule004LinearPowerTimesZetaReduction.body rubi08_07Rule004LinearPowerTimesZetaReduction.result rubi08_07Rule004LinearPowerTimesZetaReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_07Rule004LinearPowerTimesZetaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head, zc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "s" = s at *
  have h0 : s + -1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  have h1 : s + -1 ≠ 1 := fun h => hcs.2.1 (by linear_combination h)
  have hb : b ≠ 0 := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((Section08_07.hasDerivAt_pow_linear K hF.1.self_of_nhds).fun_mul
    (zc.comp h0 h1 hF.2.2.self_of_nhds)).mul_const (-(b * (s + -1))⁻¹)).fun_add
      (hΦ.const_mul (d * m * (b * (s + -1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [neg_add_cancel_right, sub_eq_add_neg m]
  field_simp
  ring

theorem rubi08_07Rule004LinearPowerTimesZetaReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule004LinearPowerTimesZetaReduction.heads rubi08_07Rule004LinearPowerTimesZetaReduction .real :=
  ⟨Section08_07.allHeadsHaveMeaning_real, fun E hE => rubi08_07Rule004LinearPowerTimesZetaReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_07.ZetaDerivativeLaws.real hE (.head _))⟩

theorem rubi08_07Rule004LinearPowerTimesZetaReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule004LinearPowerTimesZetaReduction.heads rubi08_07Rule004LinearPowerTimesZetaReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_complex, fun E hE =>
    rubi08_07Rule004LinearPowerTimesZetaReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_07.ZetaDerivativeLaws.complex hE (.head _))⟩

theorem rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (zc : Section08_07.ZetaDerivativeLaws I Z D)
    (L : ∀ m : 𝕜, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate.conditions rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate.body
      rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate.result rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head,
    zc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "s" = s at *
  have hm : m + 1 ≠ 0 := L m (by tauto)
  have hd : d ≠ 0 := by tauto
  have hs : s ≠ 0 := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((Section08_07.hasDerivAt_pow_linear K hp.self_of_nhds).fun_mul
    (zc.comp hs hcs.1 hF.2.2.self_of_nhds)).mul_const (d * (m + 1))⁻¹).fun_add
      (hΦ.const_mul (b * s * (d * (m + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate.heads rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate .real :=
  ⟨Section08_07.allHeadsHaveMeaning_real, fun E hE => rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_07.ZetaDerivativeLaws.real hE (.head _)) fun m (h : m < -1) h' => by linarith⟩

theorem rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate.heads rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_complex, fun E hE => rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_07.ZetaDerivativeLaws.complex hE (.head _)) fun m h h' => by
      have h2 : m.re < (-1 : ℂ).re := h.2.2
      have h3 := congrArg Complex.re h'
      simp at h2 h3
      linarith⟩

/-- The point of the counterexample to 8.7 #5: `s = 0`, `m = -2`, `a = b = c = d = 1`. -/
def rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment : String → 𝕜 := fun v => if v = "s" then 0 else if v = "m" then -2 else 1

theorem rubi08_07Rule005LinearPowerTimesZetaReduction_not_holds_of_laws (K : PowerDerivativeLaws I P) (zc : Section08_07.ZetaDerivativeLaws I Z D) (hD : D ∈ 𝓝 1)
    (hc : I.lt (-2) (-1)) (h2 : (2 : 𝕜) ≠ 0) :
    ¬ ReductionHoldsForAllExponents I P "x" rubi08_07Rule005LinearPowerTimesZetaReduction.conditions rubi08_07Rule005LinearPowerTimesZetaReduction.body rubi08_07Rule005LinearPowerTimesZetaReduction.result rubi08_07Rule005LinearPowerTimesZetaReduction.integrals := by
  intro h
  have hcont : Tendsto (fun v : 𝕜 => 1 + v) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun v : 𝕜 => 1 + v := by fun_prop
    simpa using hc.tendsto 0
  have := h rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment
    (by simpa [rubi08_07Rule005LinearPowerTimesZetaReduction, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h2.symm] using hc) 0 (by
      filter_upwards [hcont hD, hcont (isOpen_ne.mem_nhds one_ne_zero)] with v hv hv0
      have hp := K.int_defined (1 + v) (-2) hv0
      push_cast at hp
      simpa [rubi08_07Rule005LinearPowerTimesZetaReduction, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, zc.dom, hp] using hv)
  have h1 := (this.1 _ (List.mem_singleton.2 rfl)).self_of_nhds
  simp [rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, zc.dom] at h1

/-- 8.7 #5 fails over `ℝ` at `s = 0`, `m = -2`, `a = b = c = d = 1`, at `x = 0`: the integrand
`(1 + x)^(-2) Zeta[0, 1 + x]` is defined there, and the remaining integral has `Zeta[1, 1 + x]`, which
has no value.  Mathematica leaves `Zeta[0, 1 + x]` as it is, so RUBI's pattern matches it. -/
theorem rubi08_07Rule005LinearPowerTimesZetaReduction_not_holds_real : ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReduction.heads rubi08_07Rule005LinearPowerTimesZetaReduction .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi08_07Rule005LinearPowerTimesZetaReduction.heads hsup
  exact rubi08_07Rule005LinearPowerTimesZetaReduction_not_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_07.ZetaDerivativeLaws.real hE (.head _))
    (Ioi_mem_nhds one_pos) (show (-2 : ℝ) < -1 by norm_num) two_ne_zero (h E hE)

/-- 8.7 #5 fails over `ℂ` at the same point. -/
theorem rubi08_07Rule005LinearPowerTimesZetaReduction_not_holds_complex : ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReduction.heads rubi08_07Rule005LinearPowerTimesZetaReduction .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi08_07Rule005LinearPowerTimesZetaReduction.heads hsup
  exact rubi08_07Rule005LinearPowerTimesZetaReduction_not_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_07.ZetaDerivativeLaws.complex hE (.head _))
    ((isOpen_lt_re 0).mem_nhds (by simp)) ⟨by simp, by simp, by norm_num⟩ two_ne_zero (h E hE)

end

end OSR.Rubi
