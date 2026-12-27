module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRule043
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.Hypergeometric2F1Range
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b xⁿ)^p dx` for `a > 0`, with `₂F₁(-p, 1/n; 1/n + 1; -b xⁿ/a)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `₂F₁` of a binomial, for an exponent that is a natural number or not an integer. -/
theorem rubi01_01_03_01Rule043BinomialPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_01Rule043BinomialPowerClosedForm.conditions rubi01_01_03_01Rule043BinomialPowerClosedForm.body rubi01_01_03_01Rule043BinomialPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule043BinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨h1, h2, h0, hB, hn⟩ := hcs
  have hr := Hypergeometric2F1DerivativeLaws.IsAdmissibleBinomialExponent.of_int_or_pos_of_not_int_or_nonneg H h0 h1 h2
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos (hB.imp (·.2) (·.2))
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have t0 := K.ne_zero _ _ p1
  refine ⟨⟨(H.pow_eq_mul_pow_inv_mul_of_admissible K A hr p2).2.1, ⟨.inl hn, hF1, .inl h0⟩,
    hF2.mono fun v hv => (H.binomial_domain_and_pow_eq_of_admissible K A hr hB' rfl hv).1⟩, ?_⟩
  have h := H.hasDerivAt_binomial_power_antiderivative_of_admissible K A (w := fun v => P.pow v n) (y := fun v => v) (ρ := n * t⁻¹)
    hr hB' rfl p2 ((K.hasDerivAt_pow_div p1).congr_deriv (by ring))
    ((hasDerivAt_id' t).congr_deriv (by field_simp))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rubi01_01_03_01Rule043BinomialPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule043BinomialPowerClosedForm.heads rubi01_01_03_01Rule043BinomialPowerClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_03_01Rule043BinomialPowerClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_01Rule043BinomialPowerClosedForm.heads]) hE)⟩

theorem rubi01_01_03_01Rule043BinomialPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule043BinomialPowerClosedForm.heads rubi01_01_03_01Rule043BinomialPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_03_01Rule043BinomialPowerClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_03_01Rule043BinomialPowerClosedForm.heads]) hE)⟩

end

end OSR.Rubi
