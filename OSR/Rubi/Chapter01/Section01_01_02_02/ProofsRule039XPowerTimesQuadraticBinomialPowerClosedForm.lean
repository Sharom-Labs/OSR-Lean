module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRule039
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Range
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (c x)^m (a + b x²)^p dx` for `a > 0`, with `₂F₁(-p, (m+1)/2; (m+3)/2; -b x²/a)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `₂F₁` of a binomial, for an exponent that is a natural number or not an integer. -/
theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨h1, h2, h0, hB⟩ := hcs
  have hr := Hypergeometric2F1DerivativeLaws.IsAdmissibleBinomialExponent.of_int_or_pos_of_not_int_or_nonneg H h0 h1 h2
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos hB
  have hm : m + 1 ≠ 0 := left_ne_zero_of_mul (Hypergeometric2F1DerivativeLaws.ne_zero_of_not_isNonpositiveInteger hB')
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have hc : c ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨(H.pow_eq_mul_pow_inv_mul_of_admissible K A hr p2).2.1, hF1.mono fun v hv => K.defined_add_one hv⟩,
    .inl ⟨hc, hm⟩⟩, .inl h0, hF2.mono fun v hv => (H.binomial_domain_and_pow_eq_of_admissible K A hr hB' rfl hv).1⟩, ?_⟩
  have h := (H.hasDerivAt_binomial_power_antiderivative_of_admissible K A (w := fun v => v ^ 2) (y := fun v => P.pow (c * v) (m + 1))
    (ρ := 2 * t⁻¹) hr hB' rfl p2 ((hasDerivAt_pow 2 t).congr_deriv (by push_cast; field_simp))
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))).mul_const
      ((m + 1)⁻¹ * c⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.heads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.heads]) hE)⟩

theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.heads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.heads]) hE)⟩

end

end OSR.Rubi
