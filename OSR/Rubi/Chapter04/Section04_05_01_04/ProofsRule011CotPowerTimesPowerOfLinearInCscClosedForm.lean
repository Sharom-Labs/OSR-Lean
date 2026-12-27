module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRule011
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.CotangentAppell
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md)

`∫ (e cot u)^m (a + b csc u)^n du` for `a² = b²` and `a > 0`, over ℝ: with
`w = (a - b csc u)/(a + b csc u)`, `1 + w = 2 a/(a + b csc u)`, `1 - w = 2 b csc u/(a + b csc u)`, and
`cot² u = -(a - b csc u)(a + b csc u)/a²`.  Over ℂ `1 - w` can be on the cut of `F₁`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (C : TrigAndExpLaws I)
    (reg : ∀ a b u n : 𝕜, a ^ 2 + -b ^ 2 = 0 → I.lt 0 a → (∀ k : ℤ, n ≠ k) → I.sin u ≠ 0 →
      P.powDefined (a + b * (I.sin u)⁻¹) n → (∀ q, P.powDefined 2 q ∧
        P.powDefined (a * (a + b * (I.sin u)⁻¹)⁻¹) q ∧
        P.powDefined (2 * (a * (a + b * (I.sin u)⁻¹)⁻¹)) q) ∧
      Off ((b * (I.sin u)⁻¹ + -a) * (a + b * (I.sin u)⁻¹)⁻¹) ∧
      Off ((a + -(b * (I.sin u)⁻¹)) * (a + b * (I.sin u)⁻¹)⁻¹)) (h2 : I.lt 0 2) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate.conditions rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate.body
      rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
    I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b,
    env "n" = n at *
  obtain ⟨hab, hn, e0, d0, -, a0, b0, ha, hB'⟩ := hcs
  have hB : ¬IsNonpositiveInteger ((m + 1) * 2⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) fun h => H.pos _ h
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  simp only [C.csc_eq, C.cot_eq] at hF ⊢
  obtain ⟨⟨hF1, hF2⟩, hF3, hF4⟩ := hF
  have R : ∀ v, I.fnDefined .csc (c + d * v) → P.powDefined (a + b * (I.sin (c + d * v))⁻¹) n → _ :=
    fun v h1 h2 => reg a b (c + d * v) n hab ha hn (C.csc_ne _ h1) h2
  have s0 := C.csc_ne _ hF3.self_of_nhds
  have p1 := hF2.self_of_nhds
  have p2 := hF4.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := R t hF3.self_of_nhds p2
  refine ⟨⟨⟨⟨⟨⟨(r1 _).1, hF1, hF2.mono fun v hv => K.defined_add_one hv⟩, hF3, hF4⟩,
    .inl ⟨⟨d0, e0⟩, hm⟩⟩, ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    (hF3.and hF4).mono fun v hv => ((R v hv.1 hv.2).1 _).2.1⟩,
    ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    (hF3.and hF4).mono fun v hv => ⟨by ring, hB, .inl (R v hv.1 hv.2).2.1, .inl (R v hv.1 hv.2).2.2⟩⟩,
    ?_⟩
  exact hasDerivAt_cotangent_appell K A H C h2 hab a0 b0 e0 d0 hB s0 p1 p2 r1 r2 r3

theorem rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate.heads rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate .real := by
  refine ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (PowerAlgebraLaws.real_with_heads E) (AppellF1DerivativeLaws.real (by simp [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNondegenerate.heads, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm.heads]) hE)
    (TrigAndExpLaws.realWithHeads E) (fun a b u n hab ha hn hs hX => ?_) two_pos⟩
  change Real.sin u ≠ 0 at hs
  change 0 < a at ha
  change 0 < a + b * (Real.sin u)⁻¹ ∨ _ at hX
  have hX := hX.resolve_right fun h => h.2.elim hn
  have h1 : a ^ 2 ≤ (b * (Real.sin u)⁻¹) ^ 2 := by
    have h2 : 1 ≤ ((Real.sin u) ^ 2)⁻¹ :=
      (one_le_inv₀ (sq_pos_of_ne_zero hs)).2 (Real.sin_sq_le_one u)
    rw [mul_pow, inv_pow, show b ^ 2 = a ^ 2 by linarith]
    exact le_mul_of_one_le_right (sq_nonneg a) h2
  have h3 : 0 < b * (Real.sin u)⁻¹ := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨fun q => ⟨.inl two_pos, .inl (mul_pos ha (_root_.inv_pos.2 hX)),
    .inl (mul_pos two_pos (mul_pos ha (_root_.inv_pos.2 hX)))⟩, ?_, ?_⟩
  · change (b * (Real.sin u)⁻¹ + -a) * (a + b * (Real.sin u)⁻¹)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hX]
    linarith
  · change (a + -(b * (Real.sin u)⁻¹)) * (a + b * (Real.sin u)⁻¹)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hX]
    linarith

end

end OSR.Rubi
