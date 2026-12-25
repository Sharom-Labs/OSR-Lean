module

public import OSR.FractionalPower.Functions
public import OSR.Heads.PolyLog

@[expose] public section

/-! # Lemmas for the rules with `PolyLog`

`PolyLogDerivativeLaws I L D` collects what the proofs use about the polylogarithm of an interpretation;
`PolyLogDerivativeLaws.real` and `PolyLogDerivativeLaws.complex` establish it, so one proof serves both domains.
The argument of a rule is `c g(x)` with `g(x) ≠ 0`; `hasDerivAt_const_mul_comp` is the derivative of
`Li_(s+1)` there, and the other lemmas are its instances for the arguments RUBI uses:
`a (b x^p)^q`, `c (a + b x)^p`, `e x^q`, and `d (F^(c (a + b x)))^p`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `I` reads `PolyLog[s, z]` as `L s z`, defined for `z` in `D`. -/
structure PolyLogDerivativeLaws (I : FieldInterpretation 𝕜) (L : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ s z, I.ext.head ⟨"rubi1", "PolyLog"⟩ [s, z] = L s z
  dom : ∀ s z, I.ext.headDefined ⟨"rubi1", "PolyLog"⟩ [s, z] ↔ z ∈ D
  /-- `Li_s' z = Li_(s-1) z / z`. -/
  deriv : ∀ s, ∀ z ∈ D, z ≠ 0 → HasDerivAt (L s) (L (s - 1) z / z) z
  zero : ∀ s, L s 0 = 0
  one : ∀ z ∈ D, L 1 z = -I.ln (1 - z)

theorem PolyLogDerivativeLaws.real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.polyLog]) :
    PolyLogDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) Heads.realPolyLog {x | x < 1} := by
  have h := hE Heads.polyLog (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.polyLog] at h
  exact ⟨fun s z => (h [s, z]).1, fun s z => (h [s, z]).2,
    fun s _ hz h0 => Heads.hasDerivAt_realPolyLog s hz h0, Heads.realPolyLog_zero_right,
    fun _ hz => Heads.realPolyLog_one hz⟩

theorem PolyLogDerivativeLaws.complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.polyLog]) :
    PolyLogDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexPolyLog Heads.polyLogPlane := by
  have h := hE Heads.polyLog (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.polyLog] at h
  exact ⟨fun s z => (h [s, z]).1, fun s z => (h [s, z]).2,
    fun s _ hz h0 => Heads.hasDerivAt_complexPolyLog s hz h0, Heads.complexPolyLog_zero_right,
    fun _ hz => Heads.complexPolyLog_one hz⟩

namespace PolyLogDerivativeLaws

variable {I : FieldInterpretation 𝕜} {P : PowerExtension I} {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

/-- The derivative of `Li_(s+1) (c g(v))` where `g ≠ 0`; `c = 0` is allowed. -/
theorem hasDerivAt_const_mul_comp (lc : PolyLogDerivativeLaws I L D) {g : 𝕜 → 𝕜} {g' c s t : 𝕜} (hD : c * g t ∈ D)
    (hg0 : g t ≠ 0) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun v => L (s + 1) (c * g v)) (L s (c * g t) * (g' / g t)) t := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa [lc.zero] using hasDerivAt_const t (0 : 𝕜)
  · have h := (lc.deriv (s + 1) _ hD (mul_ne_zero hc hg0)).comp t (hg.const_mul c)
    rw [add_sub_cancel_right] at h
    refine h.congr_deriv ?_
    field_simp

/-- The derivative of `Li_(s+1) (e v^q)`. -/
theorem hasDerivAt_pow (lc : PolyLogDerivativeLaws I L D) (K : PowerDerivativeLaws I P) {e q s t : 𝕜}
    (hq : P.powDefined t q) (hD : e * P.pow t q ∈ D) (h0 : P.pow t q ≠ 0) :
    HasDerivAt (fun v => L (s + 1) (e * P.pow v q)) (L s (e * P.pow t q) * (q / t)) t := by
  have ht := K.ne_zero _ _ hq
  refine (lc.hasDerivAt_const_mul_comp (g := fun v => P.pow v q) hD h0 (K.hasDerivAt_pow_div hq)).congr_deriv ?_
  field_simp

/-- The derivative of `Li_(s+1) (a (b v^p)^q)`. -/
theorem hasDerivAt_pow_pow (lc : PolyLogDerivativeLaws I L D) (K : PowerDerivativeLaws I P) {a b p q s t : 𝕜}
    (hp : P.powDefined t p) (hq : P.powDefined (b * P.pow t p) q)
    (hD : a * P.pow (b * P.pow t p) q ∈ D) (h0 : P.pow (b * P.pow t p) q ≠ 0) :
    HasDerivAt (fun v => L (s + 1) (a * P.pow (b * P.pow v p) q))
      (L s (a * P.pow (b * P.pow t p) q) * (p * q / t)) t := by
  have ht := K.ne_zero _ _ hp
  have hb := K.ne_zero _ _ hq
  have hb0 := left_ne_zero_of_mul hb
  have hx := right_ne_zero_of_mul hb
  refine (lc.hasDerivAt_const_mul_comp (g := fun v => P.pow (b * P.pow v p) q) hD h0
    (K.hasDerivAt_comp_div (f := fun v => b * P.pow v p) hq
      ((K.hasDerivAt_pow_div hp).const_mul b))).congr_deriv ?_
  field_simp

/-- The derivative of `Li_(s+1) (c (a + b v)^p)`. -/
theorem hasDerivAt_affine_pow (lc : PolyLogDerivativeLaws I L D) (K : PowerDerivativeLaws I P) {a b c p s t : 𝕜}
    (hp : P.powDefined (a + b * t) p) (hD : c * P.pow (a + b * t) p ∈ D)
    (h0 : P.pow (a + b * t) p ≠ 0) :
    HasDerivAt (fun v => L (s + 1) (c * P.pow (a + b * v) p))
      (L s (c * P.pow (a + b * t) p) * (p * b / (a + b * t))) t := by
  have ht := K.ne_zero _ _ hp
  refine (lc.hasDerivAt_const_mul_comp (g := fun v => P.pow (a + b * v) p) hD h0
    (K.hasDerivAt_affine_pow_div hp)).congr_deriv ?_
  field_simp

/-- The derivative of `Li_(s+1) (d (F^(c (a + b v)))^p)`. -/
theorem hasDerivAt_exp_pow (lc : PolyLogDerivativeLaws I L D) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {F a b c d p s t : 𝕜} (hF : I.lnDefined F) (hp : P.powDefined (P.pow F (c * (a + b * t))) p)
    (hD : d * P.pow (P.pow F (c * (a + b * t))) p ∈ D) :
    HasDerivAt (fun v => L (s + 1) (d * P.pow (P.pow F (c * (a + b * v))) p))
      (L s (d * P.pow (P.pow F (c * (a + b * t))) p) * (b * c * p * I.ln F)) t := by
  have hu := K.ne_zero _ _ hp
  have hl : HasDerivAt (fun v => c * (a + b * v)) (c * b) t := by
    simpa using (((hasDerivAt_id t).const_mul b).const_add a).const_mul c
  have he := hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (A.const_base F _ hF) hl
  have h0 := A.ne_zero _ _ hp
  refine (lc.hasDerivAt_const_mul_comp (g := fun v => P.pow (P.pow F (c * (a + b * v))) p) hD h0
    (K.hasDerivAt_comp_div (f := fun v => P.pow F (c * (a + b * v))) hp he)).congr_deriv ?_
  field_simp

end PolyLogDerivativeLaws

/-! ### The laws of logarithms and powers with heads -/

theorem polyLog_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.polyLog] := by
  simp [AllHeadsHaveMeaning, Heads.polyLog]

theorem polyLog_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.polyLog] := by
  simp [AllHeadsHaveMeaning, Heads.polyLog]

end OSR.Toolkit
