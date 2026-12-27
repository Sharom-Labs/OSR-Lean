module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules073To078AndVersion4_16Rules061To066
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x)^m (c + d x)^n (e + f x)^p dx`: with `w` one of the linear terms, the other two are
`1 - z₁` and `1 - z₂` up to constant factors, where `z₁` and `z₂` are multiples of `w`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have b0 : b ≠ 0 := by tauto
  have hc : I.lt 0 c := by tauto
  have c0 := (H.inv_pos c hc).2
  have e0 : e ≠ 0 := by tauto
  have hn := H.exponent_not_int_and_pos_or_eq_natCast (l := c) (p := n) (.inr hc) (.inl hcs.2.1)
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := e) (p := p) (by tauto) (by tauto)
  have hB : ¬IsNonpositiveInteger (m + 1) :=
    Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨⟨(AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hn p2).2.1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A e0 hp p4).2.1⟩,
    hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨b0, hm1⟩⟩, ⟨.inl c0, .inl e0⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hn hv.1).1,
      (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A e0 hp hv.2).1⟩⟩, ?_⟩
  have h := (AppellF1DerivativeLaws.hasDerivAt_two_binomial_powers K H A (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1))
    (σ := t⁻¹ * P.pow (b * t) (m + 1)) c0 e0 hn hp hB p2 p4
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp)) (hasDerivAt_id' t)
    (by field_simp)).mul_const ((m + 1)⁻¹ * b⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have b0 : b ≠ 0 := by tauto
  have hc : I.lt 0 c := by tauto
  have c0 := (H.inv_pos c hc).2
  have e0 : e ≠ 0 := by tauto
  have hn := H.exponent_not_int_and_pos_or_eq_natCast (l := c) (p := n) (.inr hc) (.inl hcs.2.1)
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := e) (p := p) (by tauto) (by tauto)
  have hB : ¬IsNonpositiveInteger (m + 1) :=
    Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨⟨(AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hn p2).2.1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A e0 hp p4).2.1⟩,
    hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨b0, hm1⟩⟩, ⟨.inl c0, .inl e0⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hn hv.1).1,
      (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A e0 hp hv.2).1⟩⟩, ?_⟩
  have h := (AppellF1DerivativeLaws.hasDerivAt_two_binomial_powers K H A (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1))
    (σ := t⁻¹ * P.pow (b * t) (m + 1)) c0 e0 hn hp hB p2 p4
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp)) (hasDerivAt_id' t)
    (by field_simp)).mul_const ((m + 1)⁻¹ * b⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hn : ∀ k : ℤ, n ≠ k := by tauto
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have c0 : c ≠ 0 := by tauto
  have d0 : d ≠ 0 := by tauto
  have hD : d * e + -(c * f) ≠ 0 := by tauto
  have L0 : d * (d * e + -(c * f))⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero hD)
  have hm := H.exponent_not_int_and_pos_or_eq_natCast (p := m) (.inr hl) (.inl hcs.1)
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := d * (d * e + -(c * f))⁻¹) (p := p) (by tauto) (by tauto)
  have hB : ¬IsNonpositiveInteger (n + 1) :=
    Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast fun k h => hn (k - 1) (by push_cast; linear_combination h)
  have hm1 : n + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have s1 : ∀ v, P.powDefined (b * v) m → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := 1 + d * v * c⁻¹) l0 hm hv (by field_simp; ring)
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(f * (c + d * v) * (d * e + -(c * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p1
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl ⟨b0, c0⟩, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨d0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl c0, .inl hD⟩,
    (hF1.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k1 : ∀ v, 1 + d * v * c⁻¹ = c⁻¹ * (c + d * v) := fun v => by field_simp
  have k2 : ∀ v, -(f * (c + d * v) * (d * e + -(c * f))⁻¹) =
      -(f * (d * e + -(c * f))⁻¹) * (c + d * v) := fun v => by ring
  simp only [k1, k2] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -m) (b₂ := -p) (w := fun v => c + d * v)
    (y := fun v => P.pow (c + d * v) (n + 1)) (σ := d * (c + d * t)⁻¹ * P.pow (c + d * t) (n + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p2)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul d).const_add c) (by field_simp)).mul_const
    ((P.pow (d * (d * e + -(c * f))⁻¹) p)⁻¹ * ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ *
      ((n + 1)⁻¹ * d⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one n u0]
  generalize P.pow (d * (d * e + -(c * f))⁻¹) p = L at *
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = M at *
  field_simp

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hn : ∀ k : ℤ, n ≠ k := by tauto
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have c0 : c ≠ 0 := by tauto
  have d0 : d ≠ 0 := by tauto
  have hD : d * e + -(c * f) ≠ 0 := by tauto
  have L0 : d * (d * e + -(c * f))⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero hD)
  have hm := H.exponent_not_int_and_pos_or_eq_natCast (p := m) (.inr hl) (.inl hcs.1)
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := d * (d * e + -(c * f))⁻¹) (p := p) (by tauto) (by tauto)
  have hB : ¬IsNonpositiveInteger (n + 1) :=
    Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast fun k h => hn (k - 1) (by push_cast; linear_combination h)
  have hm1 : n + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have s1 : ∀ v, P.powDefined (b * v) m → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := 1 + d * v * c⁻¹) l0 hm hv (by field_simp; ring)
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(f * (c + d * v) * (d * e + -(c * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p1
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl ⟨b0, c0⟩, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨d0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl c0, .inl hD⟩,
    (hF1.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k1 : ∀ v, 1 + d * v * c⁻¹ = c⁻¹ * (c + d * v) := fun v => by field_simp
  have k2 : ∀ v, -(f * (c + d * v) * (d * e + -(c * f))⁻¹) =
      -(f * (d * e + -(c * f))⁻¹) * (c + d * v) := fun v => by ring
  simp only [k1, k2] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -m) (b₂ := -p) (w := fun v => c + d * v)
    (y := fun v => P.pow (c + d * v) (n + 1)) (σ := d * (c + d * t)⁻¹ * P.pow (c + d * t) (n + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p2)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul d).const_add c) (by field_simp)).mul_const
    ((P.pow (d * (d * e + -(c * f))⁻¹) p)⁻¹ * ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ *
      ((n + 1)⁻¹ * d⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one n u0]
  generalize P.pow (d * (d * e + -(c * f))⁻¹) p = L at *
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = M at *
  field_simp

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.conditions rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.body rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h2, ⟨j, hj⟩, h4, h5, b0, hC, hD⟩ := hcs
  have l0 : b * (b * c + -(a * d))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hC)
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hn := H.exponent_not_int_and_pos_or_eq_natCast (h1.imp_right (·.2)) h2
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := b * (b * e + -(a * f))⁻¹) (.inl ⟨j, hj⟩) (.inr h4)
  have hB : ¬IsNonpositiveInteger (m + 1) := h5.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (H.pos _)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  have q0 : P.powDefined b (p + 1) ∧ P.pow b (p + 1) = b ^ j * b := by
    have e : p + 1 = ((j + 1 : ℤ) : 𝕜) := by rw [hj]; push_cast; ring
    rw [e, K.pow_int, zpow_add_one₀ b0]
    exact ⟨K.int_defined _ _ b0, rfl⟩
  have q1 : P.pow (b * e + -(a * f)) p = (b * e + -(a * f)) ^ j := by rw [hj, K.pow_int]
  have q2 : P.pow (b * (b * e + -(a * f))⁻¹) p = b ^ j * ((b * e + -(a * f)) ^ j)⁻¹ := by
    rw [hj, K.pow_int, mul_zpow, inv_zpow]
  have b1 := zpow_ne_zero j b0
  have D1 := zpow_ne_zero j hD
  refine ⟨⟨⟨⟨hj ▸ K.int_defined _ _ hD, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨q0.1, .inl hC, d₁⟩, .inl ⟨⟨q0.2 ▸ mul_ne_zero b1 b0, hm1⟩, n₁⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  rw [q0.2, q1]
  rw [q2] at e₂ n₂
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((b * e + -(a * f)) ^ j * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * (b ^ j * b)⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize (b * e + -(a * f)) ^ j = E at *
  generalize b ^ j = B at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule076ThreeLinearPowersClosedForm .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Rule076ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule076ThreeLinearPowersClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Rule076ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.conditions rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.body rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h2, ⟨j, hj⟩, h4, h5, b0, hC, hD⟩ := hcs
  have l0 : b * (b * c + -(a * d))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hC)
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hn := H.exponent_not_int_and_pos_or_eq_natCast (h1.imp_right (·.2)) h2
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := b * (b * e + -(a * f))⁻¹) (.inl ⟨j, hj⟩) (.inr h4)
  have hB : ¬IsNonpositiveInteger (m + 1) := h5.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (H.pos _)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  have q0 : P.powDefined b (p + 1) ∧ P.pow b (p + 1) = b ^ j * b := by
    have e : p + 1 = ((j + 1 : ℤ) : 𝕜) := by rw [hj]; push_cast; ring
    rw [e, K.pow_int, zpow_add_one₀ b0]
    exact ⟨K.int_defined _ _ b0, rfl⟩
  have q1 : P.pow (b * e + -(a * f)) p = (b * e + -(a * f)) ^ j := by rw [hj, K.pow_int]
  have q2 : P.pow (b * (b * e + -(a * f))⁻¹) p = b ^ j * ((b * e + -(a * f)) ^ j)⁻¹ := by
    rw [hj, K.pow_int, mul_zpow, inv_zpow]
  have b1 := zpow_ne_zero j b0
  have D1 := zpow_ne_zero j hD
  refine ⟨⟨⟨⟨hj ▸ K.int_defined _ _ hD, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨q0.1, .inl hC, d₁⟩, .inl ⟨⟨q0.2 ▸ mul_ne_zero b1 b0, hm1⟩, n₁⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  rw [q0.2, q1]
  rw [q2] at e₂ n₂
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((b * e + -(a * f)) ^ j * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * (b ^ j * b)⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize (b * e + -(a * f)) ^ j = E at *
  generalize b ^ j = B at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.conditions rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.body rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h2, h3, h4, h5, b0, hC, hD⟩ := hcs
  have l0 : b * (b * c + -(a * d))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hC)
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hn := H.exponent_not_int_and_pos_or_eq_natCast (h1.imp_right (·.2)) h2
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (h3.imp_right (·.2)) h4
  have hB : ¬IsNonpositiveInteger (m + 1) := h5.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (H.pos _)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl hC, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨b0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((P.pow (b * (b * e + -(a * f))⁻¹) p)⁻¹ * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * b⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize P.pow (b * (b * e + -(a * f))⁻¹) p = L at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule078ThreeLinearPowersClosedForm .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Rule078ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule078ThreeLinearPowersClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Rule078ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.conditions rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.body rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h2, h3, h4, h5, b0, hC, hD⟩ := hcs
  have l0 : b * (b * c + -(a * d))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hC)
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hn := H.exponent_not_int_and_pos_or_eq_natCast (h1.imp_right (·.2)) h2
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (h3.imp_right (·.2)) h4
  have hB : ¬IsNonpositiveInteger (m + 1) := h5.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (H.pos _)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl hC, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨b0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((P.pow (b * (b * e + -(a * f))⁻¹) p)⁻¹ * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * b⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize P.pow (b * (b * e + -(a * f))⁻¹) p = L at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.heads]) hE)⟩

end

end OSR.Rubi
