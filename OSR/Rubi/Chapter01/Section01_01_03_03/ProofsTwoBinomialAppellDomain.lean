module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRule066
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b xⁿ)^p (c + d xⁿ)^q dx = a^p c^q x F₁(1/n; -p, -q; 1/n + 1; -b xⁿ/a, -d xⁿ/c)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The Appell formula does not need nonconstant or distinct binomials. -/
def rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain : CalculusRule := { rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:51"
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .or (.nint (.var "q")) (.ge (.var "q") (.int 0)),
    .or (.nint (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.int 0))] }

noncomputable def rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.heads : List HeadSemantics := rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate.heads

theorem rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.conditions rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.body rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.result := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain, rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, n0, c0, hp', hq', hB'⟩ := hcs
  have hp := H.exponent_not_int_and_pos_or_eq_natCast (l := a) (p := p) ha hp'
  have hq := H.exponent_not_int_and_pos_or_eq_natCast (l := c) (p := q) hc hq'
  have hB : ¬IsNonpositiveInteger (n⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => H.pos _ h.2
  obtain ⟨⟨hF3, hF2⟩, -, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p3 := hF3.self_of_nhds
  have t0 := K.ne_zero _ _ p3
  refine ⟨⟨⟨(AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp p2).2.1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq p4).2.1⟩, ⟨.inl n0, ⟨hF3, .inl a0⟩, hF3, .inl c0⟩, (hF2.and hF4).mono fun v hv =>
      ⟨by ring, hB, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A a0 hp hv.1).1, (AppellF1DerivativeLaws.add_mul_pow_eq_pow_mul_one_sub_pow K H A c0 hq hv.2).1⟩⟩, ?_⟩
  have h := AppellF1DerivativeLaws.hasDerivAt_two_binomial_powers K H A (w := fun v => P.pow v n) (y := fun v => v) (σ := n)
    a0 c0 hp hq hB p2 p4 ((hasDerivAt_id' t).congr_deriv (by field_simp)) (K.hasDerivAt_pow_div p3)
    (by field_simp)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.heads rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.heads, rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_03Rule066TwoBinomialPowersClosedForm.heads]) hE)⟩

theorem rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.heads rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain.heads, rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_03Rule066TwoBinomialPowersClosedForm.heads]) hE)⟩

end

end OSR.Rubi
