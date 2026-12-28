module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRule066
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md)

`∫ (e x)^m (a + b x²)^p (c + d x²)^q dx` with `F₁((m+1)/2; -p, -q; (m+3)/2; -b x²/a, -d x²/c)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The Appell formula does not require either varying quadratic coefficient, or either order, to be nonzero. -/
def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters : CalculusRule := { rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:84"
  conditions := [
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .or (.nint (.var "q")) (.ge (.var "q") (.int 0)),
    .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))] }

noncomputable def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads : List HeadSemantics := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.heads

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.conditions rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.body rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.result := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, c0, hp', hq', hB'⟩ := hcs
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := a) (p := p) ha hp'
  have hq := H.exponent_not_int_and_pos_or_eq_natCast (l := c) (p := q) hc hq'
  have hB : ¬IsNonpositiveInteger ((m + 1) * 2⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) fun h => H.pos _ h
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have e0 : e ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨⟨(AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp p2).2.1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq p4).2.1⟩, hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨e0, hm⟩⟩,
    ⟨.inl a0, .inl c0⟩, (hF2.and hF4).mono fun v hv =>
      ⟨by ring, hB, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp hv.1).1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq hv.2).1⟩⟩, ?_⟩
  have h := (AppellF1DerivativeLaws.hasDerivAt_two_binomial_powers K H A (w := fun v => v ^ 2) (y := fun v => P.pow (e * v) (m + 1))
    (σ := 2 * t⁻¹ * P.pow (e * t) (m + 1)) a0 c0 hp hq hB p2 p4
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp)) (hasDerivAt_pow 2 t)
    (by push_cast; field_simp)).mul_const ((m + 1)⁻¹ * e⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads]) hE)⟩

/-- Both quadratic arguments are stationary at zero on this chart. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" ∨ k = "m" then 1 else 0
    (∀ c ∈ rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.body := by
  norm_num [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- Both quadratic arguments are stationary at zero on this chart. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters_instance_complex :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" ∨ k = "m" then 1 else 0
    (∀ c ∈ rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters.body := by
  norm_num [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormAtWrittenAppellParameters, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff]
  right
  norm_num [Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]



end

end OSR.Rubi
