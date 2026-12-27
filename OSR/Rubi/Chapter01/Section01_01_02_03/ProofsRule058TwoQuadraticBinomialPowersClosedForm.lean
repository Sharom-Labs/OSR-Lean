module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRule058
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^p (c + d x²)^q dx = a^p c^q x F₁(1/2; -p, -q; 3/2; -b x²/a, -d x²/c)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.conditions rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.body rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨-, ha, hc, a0, -, -, c0, -, -, hp', hq'⟩ := hcs
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := a) (p := p) ha hp'
  have hq := H.exponent_not_int_and_pos_or_eq_natCast (l := c) (p := q) hc hq'
  have hB : ¬IsNonpositiveInteger (2⁻¹ : 𝕜) := Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by field_simp)
  obtain ⟨hF2, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  refine ⟨⟨⟨(AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp p2).2.1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq p4).2.1⟩, ⟨.inl a0, .inl c0⟩, (hF2.and hF4).mono fun v hv =>
    ⟨by field_simp; norm_num, hB, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp hv.1).1,
      (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq hv.2).1⟩⟩, ?_⟩
  have h := AppellF1DerivativeLaws.hasDerivAt_two_binomial_powers K H A (w := fun v => v ^ 2) (y := fun v => v) (σ := 2)
    a0 c0 hp hq hB p2 p4 ((hasDerivAt_id' t).congr_deriv (by field_simp)) (hasDerivAt_pow 2 t)
    (by push_cast; ring)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads]) hE)⟩

end

end OSR.Rubi
