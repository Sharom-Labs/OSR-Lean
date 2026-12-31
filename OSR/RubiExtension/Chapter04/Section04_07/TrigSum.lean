module

public import OSR.RubiExtension.Exponentials.StatedSumRules
public import OSR.RubiExtension.Exponentials.SumKernel
import OSR.Toolkit.ErrorIntegrals

@[expose] public section

noncomputable section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem trig_sum_modes (g f u : ℂ) :
    g * Complex.cos u + f * Complex.sin u =
      ((g - Complex.I * f) * (2 : ℂ)⁻¹) * Complex.exp (Complex.I * u) +
      ((g + Complex.I * f) * (2 : ℂ)⁻¹) * Complex.exp (-(Complex.I * u)) := by
  have hc := Complex.two_cos u
  have hs := Complex.two_sin u
  rw [neg_mul, mul_comm u Complex.I] at hc hs
  linear_combination (g / 2) * hc + (f / 2) * hs

/-- The written trig sum primitive over ℂ. The sign selects the factored mode;
only the parameters, not the integration variable, select it. -/
theorem trig_sum_holds_complex
    {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1])
    {F a b c d e g f n s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let A := (g + s * (-Complex.I * f)) * (2 : ℂ)⁻¹
    let B := (g - s * (-Complex.I * f)) * (2 : ℂ)⁻¹
    let slope := s * (Complex.I * e)
    let β := (b * c * Complex.log F + n * slope) / (-2 * slope)
    let z := fun v => sumArgument I A B (s * (Complex.I * d) + slope * v)
    let W := fun v => P.pow F (c * (a + b * v))
    let L := fun v => g * Complex.cos (d + e * v) + f * Complex.sin (d + e * v)
    A ≠ 0 → ¬IsNonpositiveInteger β → P.powDefined (L t) n → P.powDefined (1 - z t) n →
    (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (sumWrittenPrimitive P hypergeometric2F1 W L (fun v => s * (Complex.I * d) + slope * v) z n β slope) (W t * P.pow (L t) n) t := by
  dsimp only
  intro hA hβ hp hq hc
  have he' : s * (Complex.I * e) ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) (mul_ne_zero Complex.I_ne_zero he)
  have hC : TrigAndExpLaws (FieldInterpretation.complex.withHeadInterpretation E) := TrigAndExpLaws.complexWithHeads E
  rw [sumWrittenPrimitive_eq hC]
  refine signed_sum_antiderivative (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    hC (Hypergeometric2F1DerivativeLaws.complex (by simp) hE)
    hs hA he' hβ (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) he')) ?_ ?_ _ rfl hp hq hc
  · exact complex_weight_deriv hF
  · intro v
    have h : Complex.I * d + Complex.I * e * v = Complex.I * (d + e * v) := by ring
    change _ = ((g + -Complex.I * f) * (2 : ℂ)⁻¹) * Complex.exp (Complex.I * d + Complex.I * e * v) +
      ((g - -Complex.I * f) * (2 : ℂ)⁻¹) * Complex.exp (-(Complex.I * d + Complex.I * e * v))
    rw [h, trig_sum_modes]
    ring

theorem statedSumRule_trig_holds_complex {s : ℤ} (hs : s = 1 ∨ s = -1)
    {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1, Heads.imaginaryUnit]) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (statedSumRule false s).HoldsAntiderivativeOnWrittenDomain I P (HasValueOffCuts I P .complex ["x"])
      (ConditionHoldsWithPrincipalValues I P .complex) := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp) hE
  obtain ⟨hi, hiD⟩ := imaginaryUnit_complex (by simp) hE
  have hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  have hiD' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hiD
  have hg : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1] :=
    fun head hm => hE head (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm)))
  refine ⟨rfl, fun env hcs t hdom => ?_⟩
  have hd := hdom.self_of_nhds
  simp [statedSumRule, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, hi, hiD, hi', hiD', div_eq_mul_inv,
    intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, -Complex.mul_re, -Complex.mul_im] at hcs
  obtain ⟨hF, he, hA, _hB, hb, _hn⟩ := hcs
  have hs' : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  have h := trig_sum_holds_complex hg (a := env "a") (b := env "b") (c := env "c")
    (d := env "d") (g := env "g") (f := env "f") (n := env "n") (t := t) hF he hs'
  dsimp only at h
  simp [sumArgument, div_eq_mul_inv, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation] at h
  simp [statedSumRule, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers,
    evalArgumentsWithPowers, Expr.closed, H.dom, hi, hiD, hi', hiD', div_eq_mul_inv] at hd
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hd
  simp [statedSumRule, evalWithPowers, evalArgumentsWithPowers, H.head, hi, hi', div_eq_mul_inv]
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  convert h hA ?_ ?_ ?_ ?_ using 1
  · funext w
    simp only [sumWrittenPrimitive, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv]
    have hs₀ : (s : ℂ) ≠ 0 := by rcases hs' with hs' | hs' <;> rw [hs'] <;> norm_num
    ring_nf
    field_simp [he, hs₀, Complex.I_ne_zero]
    have hI₄ : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]
      norm_num
    have negSubInv (a b : ℂ) : (-a - b)⁻¹ = -(a + b)⁻¹ := by rw [show -a - b = -(a + b) by ring, inv_neg]
    ring_nf
    simp only [Complex.I_sq, hI₄, mul_one, negSubInv]
    ring
  · rcases hb with hb | hb
    · exact Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast hb.2
    · exact H.pos _ (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, -Complex.mul_re, -Complex.mul_im] using hb.2)
  · exact hd.1.2
  · exact hd.2.1.2.1.2
  · rcases hd.2.2.2.2 with hG | hG
    · simpa only [sub_neg_eq_add] using hG.2.2
    · rcases hG with ⟨heq, _, hc⟩
      have hb := add_right_cancel heq
      simpa only [sub_neg_eq_add] using hc.imp id (fun hp => hb ▸ hp)

def rubiExtension04_07TrigSumPositiveMode.heads : List HeadSemantics := trigSumHeads

theorem rubiExtension04_07TrigSumPositiveMode_holds_complex :
    rubiExtension04_07TrigSumPositiveMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension04_07TrigSumPositiveMode.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubiExtension04_07TrigSumPositiveMode.heads, trigSumHeads, Heads.hypergeometric2F1, Heads.imaginaryUnit], ?_⟩
  exact fun E hE => statedSumRule_trig_holds_complex (.inl rfl) hE

def rubiExtension04_07TrigSumNegativeMode.heads : List HeadSemantics := trigSumHeads

theorem rubiExtension04_07TrigSumNegativeMode_holds_complex :
    rubiExtension04_07TrigSumNegativeMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension04_07TrigSumNegativeMode.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubiExtension04_07TrigSumNegativeMode.heads, trigSumHeads, Heads.hypergeometric2F1, Heads.imaginaryUnit], ?_⟩
  exact fun E hE => statedSumRule_trig_holds_complex (.inr rfl) hE

end OSR.RubiExtension.Exponentials
