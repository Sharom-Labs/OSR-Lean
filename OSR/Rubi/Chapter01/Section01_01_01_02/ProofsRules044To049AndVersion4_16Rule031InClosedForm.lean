module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules044To049AndVersion4_16Rules030To031
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Range
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x)^m (c + d x)^n dx` for `λ = b/(b c - a d) > 0`: with `z = -d (a + b x)/(b c - a d)`,
`1 - z = λ (c + d x)`.

The rules with one linear base `c + d x` for exponents that are not integers: `z = -d x/c`, or
`z = 1 + d x/c` with `1 - z = λ (b x)`, `λ = -d/(b c) > 0`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `₂F₁` of a product of powers, for an exponent that is a natural number or not an integer. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule049TwoLinearPowersClosedForm.conditions rubi01_01_01_02Rule049TwoLinearPowersClosedForm.body rubi01_01_01_02Rule049TwoLinearPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule049TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, hb, hD, hB⟩ := hcs
  have hr := Hypergeometric2F1DerivativeLaws.IsAdmissibleBinomialExponent.of_int_or_pos_of_not_int_or_nonneg H (mul_ne_zero hb (inv_ne_zero hD))
    (h1.imp_right (·.2)) h2
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos hB
  have hm1 : m + 1 ≠ 0 := Hypergeometric2F1DerivativeLaws.ne_zero_of_not_isNonpositiveInteger hB'
  obtain ⟨hF1, hF2⟩ := hF
  have e2 : ∀ v, -(d * (a + b * v) * (b * c + -(a * d))⁻¹) =
      1 - b * (b * c + -(a * d))⁻¹ * (c + d * v) := fun v => by
    linear_combination mul_inv_cancel₀ hD
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  obtain ⟨d1, e1, h4⟩ := H.pow_mul_eq_mul_pow_of_admissible K A hr p2
  have hL := A.ne_zero _ _ d1
  have hA := K.hasDerivAt_comp_div (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => 1 - b * (b * c + -(a * d))⁻¹ * (c + d * v))
      (-(b * (b * c + -(a * d))⁻¹ * d)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul d).const_add c).const_mul
      (b * (b * c + -(a * d))⁻¹)).const_sub 1
  obtain ⟨F', h5, h6⟩ := H.deriv (-n) (m + 1) _ hB' h4
  simp only [e2]
  rw [show m + 2 = m + 1 + 1 by ring]
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨Or.inl hD, d1⟩, Or.inl ⟨⟨hb, hm1⟩, hL⟩⟩,
    Or.inl hD, hF2.mono fun v hv => .inl ⟨rfl, hB', (H.pow_mul_eq_mul_pow_of_admissible K A hr hv).2.2⟩⟩,
    ((hA.mul_const _).fun_mul (h5.comp t hz)).congr_deriv ?_⟩
  rw [neg_neg, sub_sub_cancel, e1] at h6
  have hA0 := K.ne_zero _ _ p1
  rw [K.pow_add_one m hA0]
  have e3 := e2 t
  simp only [Function.comp]
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = L at *
  generalize P.pow (c + d * t) n = X at *
  generalize P.pow (a + b * t) m = Y at *
  generalize F (-n) (m + 1) (m + 1 + 1) (1 - b * (b * c + -(a * d))⁻¹ * (c + d * t)) = Q at *
  generalize 1 - b * (b * c + -(a * d))⁻¹ * (c + d * t) = z at *
  subst e3
  generalize (b * c + -(a * d))⁻¹ = E at *
  have h7 : Y * L⁻¹ * (m + 1)⁻¹ * ((m + 1) * (L * X)) = Y * X := by field_simp
  rw [← h7, ← h6]
  field_simp
  ring

theorem rubi01_01_01_02Rule049TwoLinearPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedForm.heads rubi01_01_01_02Rule049TwoLinearPowersClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule049TwoLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_02Rule049TwoLinearPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedForm.heads rubi01_01_01_02Rule049TwoLinearPowersClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule049TwoLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedForm.heads]) hE)⟩

/-- `₂F₁` of a product of powers, for an exponent that is a natural number or not an integer. -/
theorem rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.conditions rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.body rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, hb, hD, hB⟩ := hcs
  have hr := Hypergeometric2F1DerivativeLaws.IsAdmissibleBinomialExponent.of_int_or_pos_of_not_int_or_nonneg H (mul_ne_zero hb (inv_ne_zero hD))
    (h1.imp_right (·.2)) h2
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos hB
  have hm1 : m + 1 ≠ 0 := Hypergeometric2F1DerivativeLaws.ne_zero_of_not_isNonpositiveInteger hB'
  obtain ⟨hF1, hF2⟩ := hF
  have e2 : ∀ v, -(d * (a + b * v) * (b * c + -(a * d))⁻¹) =
      1 - b * (b * c + -(a * d))⁻¹ * (c + d * v) := fun v => by
    linear_combination mul_inv_cancel₀ hD
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  obtain ⟨d1, e1, h4⟩ := H.pow_mul_eq_mul_pow_of_admissible K A hr p2
  have hL := A.ne_zero _ _ d1
  have hA := K.hasDerivAt_comp_div (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => 1 - b * (b * c + -(a * d))⁻¹ * (c + d * v))
      (-(b * (b * c + -(a * d))⁻¹ * d)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul d).const_add c).const_mul
      (b * (b * c + -(a * d))⁻¹)).const_sub 1
  obtain ⟨F', h5, h6⟩ := H.deriv (-n) (m + 1) _ hB' h4
  simp only [e2]
  rw [show m + 2 = m + 1 + 1 by ring]
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨Or.inl hD, d1⟩, Or.inl ⟨⟨hb, hm1⟩, hL⟩⟩,
    Or.inl hD, hF2.mono fun v hv => .inl ⟨rfl, hB', (H.pow_mul_eq_mul_pow_of_admissible K A hr hv).2.2⟩⟩,
    ((hA.mul_const _).fun_mul (h5.comp t hz)).congr_deriv ?_⟩
  rw [neg_neg, sub_sub_cancel, e1] at h6
  have hA0 := K.ne_zero _ _ p1
  rw [K.pow_add_one m hA0]
  have e3 := e2 t
  simp only [Function.comp]
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = L at *
  generalize P.pow (c + d * t) n = X at *
  generalize P.pow (a + b * t) m = Y at *
  generalize F (-n) (m + 1) (m + 1 + 1) (1 - b * (b * c + -(a * d))⁻¹ * (c + d * t)) = Q at *
  generalize 1 - b * (b * c + -(a * d))⁻¹ * (c + d * t) = z at *
  subst e3
  generalize (b * c + -(a * d))⁻¹ = E at *
  have h7 : Y * L⁻¹ * (m + 1)⁻¹ * ((m + 1) * (L * X)) = Y * X := by field_simp
  rw [← h7, ← h6]
  field_simp
  ring

theorem rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.heads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.heads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.heads]) hE)⟩

/-- `₂F₁` of a binomial, for an exponent that is a natural number or not an integer. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.conditions rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.body rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, h0, hB⟩ := hcs
  have hr := Hypergeometric2F1DerivativeLaws.IsAdmissibleBinomialExponent.of_int_or_pos_of_not_int_or_nonneg H h0 h1 h2
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos hB
  have hm : m + 1 ≠ 0 := Hypergeometric2F1DerivativeLaws.ne_zero_of_not_isNonpositiveInteger hB'
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have hb : b ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨(H.pow_eq_mul_pow_inv_mul_of_admissible K A hr p2).2.1, hF1.mono fun v hv => K.defined_add_one hv⟩,
    .inl ⟨hb, hm⟩⟩, .inl h0,
    hF2.mono fun v hv => (H.binomial_domain_and_pow_eq_of_admissible K A hr hB' (by ring) hv).1⟩, ?_⟩
  have h := (H.hasDerivAt_binomial_power_antiderivative_of_admissible K A (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1)) (ρ := t⁻¹)
    (c := m + 2) hr hB' (by ring) p2 ((hasDerivAt_id' t).congr_deriv (by field_simp))
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))).mul_const
      ((m + 1)⁻¹ * b⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.heads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.heads]) hE)⟩

theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.heads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.heads]) hE)⟩

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.conditions rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.body rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  have hn : ∀ k : ℤ, n ≠ k := by tauto
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := by
    rcases hcs.2.1 with ⟨k, hk⟩ | h
    · exact absurd hk (hm k)
    · exact h.2
  have hb : b ≠ 0 := by tauto
  have hc : c ≠ 0 := by tauto
  have hd : d ≠ 0 := by tauto
  have hB : ¬IsNonpositiveInteger (n + 1) :=
    Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast fun k h => hn (k - 1) (by push_cast; linear_combination h)
  have hn1 : n + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linear_combination h)
  have e1 : ∀ v, 1 - (1 + d * v * c⁻¹) = -(d * (c⁻¹ * b⁻¹)) * (b * v) := fun v => by
    field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have off : ∀ v, P.powDefined (b * v) m → Off (1 + d * v * c⁻¹) := fun v hv => by
    have := H.off _ _ (H.scale _ _ _ hl hv) hm
    rwa [← e1, sub_sub_cancel] at this
  obtain ⟨d1, e2⟩ := A.mul_base _ (b * t) m (Or.inr hl) (H.scale _ _ _ hl p1) p1
  have hL := A.ne_zero _ _ d1
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨.inl ⟨hb, hc⟩, d1⟩,
    .inl ⟨⟨hd, hn1⟩, hL⟩⟩, .inl hc,
    hF1.mono fun v hv => .inl ⟨by ring, hB, .inl (off v hv)⟩⟩, ?_⟩
  have h := (H.hasDerivAt_factor_mul (a := -m) (b := n + 1) (c := n + 2) (p := m) (ρ := d * (c + d * t)⁻¹)
    (y := fun v => P.pow (c + d * v) (n + 1)) (z := fun v => 1 + d * v * c⁻¹) hB (by ring) (by ring)
    (off t p1) ((K.hasDerivAt_affine_pow_div (K.defined_add_one p2)).congr_deriv (by field_simp))
    ((((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).const_add 1 |>.congr_deriv (by
      field_simp))).const_mul
      ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ * ((n + 1)⁻¹ * d⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [e1, e2, K.pow_add_one n u0]
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = L at *
  field_simp

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) hE)⟩

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) hE)⟩

end

end OSR.Rubi
