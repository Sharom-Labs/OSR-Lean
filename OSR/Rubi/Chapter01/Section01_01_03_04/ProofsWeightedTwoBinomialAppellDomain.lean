module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRule074
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Weighted Appell primitives on the written domain

`∫ (e x)^m (a + b xⁿ)^p (c + d xⁿ)^q dx` with
`F₁((m+1)/n; -p, -q; (m+1)/n + 1; -b xⁿ/a, -d xⁿ/c)`. -/

namespace OSR.Rubi


open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- Only the scalar divisors, scalar power signs, and Appell domain constrain this primitive. -/
def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain : CalculusRule :=
  { rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate with
    id := "integration.rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:65"
    conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
      .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
      .ne (.var "a") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0),
      .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
      .or (.nint (.var "q")) (.ge (.var "q") (.int 0)),
      .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0))] }

noncomputable def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.heads : List HeadSemantics :=
  rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate.heads

private theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x"
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.conditions
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.body
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.result := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, n0, c0, hp', hq', hB'⟩ := hcs
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := a) (p := p) ha hp'
  have hq := H.exponent_not_int_and_pos_or_eq_natCast (l := c) (p := q) hc hq'
  have hB : ¬IsNonpositiveInteger ((m + 1) * n⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => H.pos _ h.2
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨⟨hF1, hF3, hF2⟩, -, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have p3 := hF3.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have e0 := left_ne_zero_of_mul u0
  have t0 := K.ne_zero _ _ p3
  have haP := (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp p2).2.1
  have hcQ := (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq p4).2.1
  refine ⟨⟨⟨⟨⟨haP, hcQ⟩, hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨e0, hm⟩⟩,
    ⟨.inl n0, ⟨hF3, .inl a0⟩, hF3, .inl c0⟩, (hF2.and hF4).mono fun v hv =>
      ⟨by ring, hB, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp hv.1).1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq hv.2).1⟩⟩, ?_⟩
  have h := (AppellF1DerivativeLaws.hasDerivAt_two_binomial_powers K H A (w := fun v => P.pow v n)
    (y := fun v => P.pow (e * v) (m + 1)) (σ := n * t⁻¹ * P.pow (e * t) (m + 1)) a0 c0 hp hq hB p2 p4
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp)) (K.hasDerivAt_pow_div p3)
    (by field_simp)).mul_const ((m + 1)⁻¹ * e⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.heads
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.heads
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAppellDomain.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads]) hE)⟩

/-- The Appell head includes coincident constant binomials. -/
example (a : ℝ) (ha : a = 1) :
    AppellF1Domain (fun v : ℝ => v < 1) a (-(1/2)) (-(1/2)) 2 0 0 := by
  subst a
  refine ⟨by norm_num, ?_, .inl (by norm_num), .inl (by norm_num)⟩
  rintro ⟨k, hk⟩
  have h : (0 : ℝ) ≤ k := by positivity
  linarith

end OSR.Rubi
