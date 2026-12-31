module

public import OSR.RubiExtension.Exponentials.StatedSumRules
public import OSR.RubiExtension.Exponentials.SumKernel

@[expose] public section

noncomputable section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The written hyperbolic sum primitive over ℝ. The sign selects the factored mode;
only the parameters, not the integration variable, select it. -/
theorem hyperbolic_sum_holds_real
    {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1])
    {F a b c d e g f n s t : ℝ} (hF : 0 < F) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let A := (g + s * (f)) * (2 : ℝ)⁻¹
    let B := (g - s * (f)) * (2 : ℝ)⁻¹
    let slope := s * (e)
    let β := (b * c * Real.log F + n * slope) / (-2 * slope)
    let z := fun v => sumArgument I A B (s * (d) + slope * v)
    let W := fun v => P.pow F (c * (a + b * v))
    let L := fun v => g * Real.cosh (d + e * v) + f * Real.sinh (d + e * v)
    A ≠ 0 → ¬IsNonpositiveInteger β → P.powDefined (L t) n → P.powDefined (1 - z t) n →
    (z t < 1 ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (sumWrittenPrimitive P realHypergeometric2F1 W L (fun v => s * d + slope * v) z n β slope) (W t * P.pow (L t) n) t := by
  dsimp only
  intro hA hβ hp hq hc
  have he' : s * (e) ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) he
  have hC : TrigAndExpLaws (FieldInterpretation.real.withHeadInterpretation E) := TrigAndExpLaws.realWithHeads E
  rw [sumWrittenPrimitive_eq hC]
  refine signed_sum_antiderivative (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    hC (Hypergeometric2F1DerivativeLaws.real (by simp) hE)
    hs hA he' hβ (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) he')) ?_ ?_ _ rfl hp hq hc
  · change HasDerivAt (fun v => F ^ (c * (a + b * v))) ((b * c * Real.log F) * F ^ (c * (a + b * t))) t
    simp only [Real.rpow_def_of_pos hF]
    have h := ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c).mul_const (Real.log F)
    simp only [mul_comm (Real.log F)]
    convert h.exp using 1
    ring
  · exact fun v => hyperbolic_sum_modes hC g f (d + e * v)

/-- The written hyperbolic sum primitive over ℂ. The sign selects the factored mode;
only the parameters, not the integration variable, select it. -/
theorem hyperbolic_sum_holds_complex
    {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1])
    {F a b c d e g f n s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let A := (g + s * (f)) * (2 : ℂ)⁻¹
    let B := (g - s * (f)) * (2 : ℂ)⁻¹
    let slope := s * (e)
    let β := (b * c * Complex.log F + n * slope) / (-2 * slope)
    let z := fun v => sumArgument I A B (s * (d) + slope * v)
    let W := fun v => P.pow F (c * (a + b * v))
    let L := fun v => g * Complex.cosh (d + e * v) + f * Complex.sinh (d + e * v)
    A ≠ 0 → ¬IsNonpositiveInteger β → P.powDefined (L t) n → P.powDefined (1 - z t) n →
    (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (sumWrittenPrimitive P hypergeometric2F1 W L (fun v => s * d + slope * v) z n β slope) (W t * P.pow (L t) n) t := by
  dsimp only
  intro hA hβ hp hq hc
  have he' : s * (e) ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) he
  have hC : TrigAndExpLaws (FieldInterpretation.complex.withHeadInterpretation E) := TrigAndExpLaws.complexWithHeads E
  rw [sumWrittenPrimitive_eq hC]
  refine signed_sum_antiderivative (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    hC (Hypergeometric2F1DerivativeLaws.complex (by simp) hE)
    hs hA he' hβ (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) he')) ?_ ?_ _ rfl hp hq hc
  · exact complex_weight_deriv hF
  · exact fun v => hyperbolic_sum_modes hC g f (d + e * v)

theorem statedSumRule_hyperbolic_holds_real {s : ℤ} (hs : s = 1 ∨ s = -1)
    {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1]) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (statedSumRule true s).HoldsAntiderivativeOnWrittenDomain I P (DefinedWithPowers I P)
      (ConditionHoldsWithPowers I P) := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp) hE
  refine ⟨rfl, fun env hcs t hdom => ?_⟩
  have hd := hdom.self_of_nhds
  simp [statedSumRule, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I, div_eq_mul_inv,
    intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hcs
  obtain ⟨hF, he, hA, _hB, hb, _hn⟩ := hcs
  have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  have h := hyperbolic_sum_holds_real hE (a := env "a") (b := env "b") (c := env "c")
    (d := env "d") (g := env "g") (f := env "f") (n := env "n") (t := t) hF he hs'
  dsimp only at h
  simp [sumArgument, div_eq_mul_inv, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation] at h
  simp [statedSumRule, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, Expr.closed, H.dom, div_eq_mul_inv] at hd
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hd
  simp [statedSumRule, evalWithPowers, evalArgumentsWithPowers, H.head, div_eq_mul_inv]
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  convert h hA ?_ ?_ ?_ ?_ using 1
  · funext w
    simp only [sumWrittenPrimitive, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, div_eq_mul_inv]
    have hs₀ : (s : ℝ) ≠ 0 := by rcases hs' with hs' | hs' <;> rw [hs'] <;> norm_num
    ring_nf
    field_simp [he, hs₀]
    ring
  · rcases hb with hb | hb
    · exact Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast hb.2
    · intro ⟨j, hj⟩
      have hj₀ : (0 : ℝ) ≤ (j : ℝ) := j.cast_nonneg
      linarith [hb.2]
  · exact hd.1.2.2
  · exact hd.2.1.2.1.2
  · rcases hd.2.2.2.2 with hG | hG
    · exact hG.2.2
    · rcases hG with ⟨heq, _, hc⟩
      have hb := add_right_cancel heq
      exact hc.imp id (fun hp => hb ▸ hp)

theorem statedSumRule_hyperbolic_holds_complex {s : ℤ} (hs : s = 1 ∨ s = -1)
    {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1]) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (statedSumRule true s).HoldsAntiderivativeOnWrittenDomain I P (HasValueOffCuts I P .complex ["x"])
      (ConditionHoldsWithPrincipalValues I P .complex) := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp) hE
  refine ⟨rfl, fun env hcs t hdom => ?_⟩
  have hd := hdom.self_of_nhds
  simp [statedSumRule, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, I, div_eq_mul_inv,
    intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, -Complex.mul_re, -Complex.mul_im] at hcs
  obtain ⟨hF, he, hA, _hB, hb, _hn⟩ := hcs
  have hs' : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  have h := hyperbolic_sum_holds_complex hE (a := env "a") (b := env "b") (c := env "c")
    (d := env "d") (g := env "g") (f := env "f") (n := env "n") (t := t) hF he hs'
  dsimp only at h
  simp [sumArgument, div_eq_mul_inv, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation] at h
  simp [statedSumRule, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, PrincipalDomain.complex, evalWithPowers,
    evalArgumentsWithPowers, Expr.closed, H.dom, div_eq_mul_inv] at hd
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hd
  simp [statedSumRule, evalWithPowers, evalArgumentsWithPowers, H.head, div_eq_mul_inv]
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  convert h hA ?_ ?_ ?_ ?_ using 1
  · funext w
    simp only [sumWrittenPrimitive, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv]
    have hs₀ : (s : ℂ) ≠ 0 := by rcases hs' with hs' | hs' <;> rw [hs'] <;> norm_num
    ring_nf
    field_simp [he, hs₀]
    ring
  · rcases hb with hb | hb
    · exact Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast hb.2
    · exact H.pos _ (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, -Complex.mul_re, -Complex.mul_im] using hb.2)
  · exact hd.1.2.2
  · exact hd.2.1.2.1.2
  · rcases hd.2.2.2.2 with hG | hG
    · simpa only [sub_neg_eq_add] using hG.2.2
    · rcases hG with ⟨heq, _, hc⟩
      have hb := add_right_cancel heq
      simpa only [sub_neg_eq_add] using hc.imp id (fun hp => hb ▸ hp)

def rubiExtension06_07HyperbolicSumPositiveMode.heads : List HeadSemantics := hyperbolicSumHeads

theorem rubiExtension06_07HyperbolicSumPositiveMode_holds_real :
    rubiExtension06_07HyperbolicSumPositiveMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumPositiveMode.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubiExtension06_07HyperbolicSumPositiveMode.heads, hyperbolicSumHeads, Heads.hypergeometric2F1], ?_⟩
  exact fun E hE => statedSumRule_hyperbolic_holds_real (.inl rfl) hE

theorem rubiExtension06_07HyperbolicSumPositiveMode_holds_complex :
    rubiExtension06_07HyperbolicSumPositiveMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumPositiveMode.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubiExtension06_07HyperbolicSumPositiveMode.heads, hyperbolicSumHeads, Heads.hypergeometric2F1], ?_⟩
  exact fun E hE => statedSumRule_hyperbolic_holds_complex (.inl rfl) hE

def rubiExtension06_07HyperbolicSumNegativeMode.heads : List HeadSemantics := hyperbolicSumHeads

theorem rubiExtension06_07HyperbolicSumNegativeMode_holds_real :
    rubiExtension06_07HyperbolicSumNegativeMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumNegativeMode.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubiExtension06_07HyperbolicSumNegativeMode.heads, hyperbolicSumHeads, Heads.hypergeometric2F1], ?_⟩
  exact fun E hE => statedSumRule_hyperbolic_holds_real (.inr rfl) hE

theorem rubiExtension06_07HyperbolicSumNegativeMode_holds_complex :
    rubiExtension06_07HyperbolicSumNegativeMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumNegativeMode.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubiExtension06_07HyperbolicSumNegativeMode.heads, hyperbolicSumHeads, Heads.hypergeometric2F1], ?_⟩
  exact fun E hE => statedSumRule_hyperbolic_holds_complex (.inr rfl) hE

end OSR.RubiExtension.Exponentials
