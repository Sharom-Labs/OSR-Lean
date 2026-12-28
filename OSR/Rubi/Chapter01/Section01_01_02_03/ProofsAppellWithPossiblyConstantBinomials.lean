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

/-- The Appell formula does not require either varying quadratic coefficient, or either order, to be nonzero. -/
def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters : CalculusRule := { rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:69"
  conditions := [
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .or (.nint (.var "q")) (.ge (.var "q") (.int 0))] }

noncomputable def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads : List HeadSemantics := rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.conditions rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.body rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.result := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, c0, hp', hq'⟩ := hcs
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

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads]) hE)⟩

/-- Both quadratic arguments are stationary at zero on this chart. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" then 1 else 0
    (∀ c ∈ rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.body := by
  norm_num [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- Both quadratic arguments are stationary at zero on this chart. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_instance_complex :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" then 1 else 0
    (∀ c ∈ rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.body := by
  norm_num [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff]

end

end OSR.Rubi
