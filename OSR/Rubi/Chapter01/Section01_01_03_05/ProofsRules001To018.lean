module

public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
public import OSR.SymDeriv
public import OSR.Toolkit.LinearCombination
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.conditions rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.body
      rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.result rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  refine ⟨⟨⟨hN, hA⟩, hN, hC⟩, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul e).add (h2.const_mul f) using 1
  ring

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_real : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_complex : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12105
  description := "RUBI 1.1.3.5 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#7"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.body
      rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, ⟨⟨ha, hn⟩, hbc⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN,
      hC.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨⟨ha, hn⟩, hbc⟩, hp⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hn) hbc) hp)
  convert (((((hasDerivAt_id' t).const_mul (a * f + -(b * e))).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 (K.defined_add_one hC0))).mul_const
      (P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1))).add
    (hΦ.const_mul (P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1))) using 1
  generalize P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) q = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * Y * (e + f * (T * t)))) * hi

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "n")) (.var "q")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "n")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.var "q") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0)]
  priority := 12124
  description := "RUBI 1.1.3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#8"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.body
      rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, -, hb, hs⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA⟩, hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, Or.inl ⟨hb, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hs)
  convert (((((hasDerivAt_id' t).const_mul f).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 hC0)).mul_const (P.pow (b * (n * (p + q + 1) + 1)) (-1))).add
    (hΦ.const_mul (P.pow (b * (n * (p + q + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + q + 1) + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) (q - 1) = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * (Y * (c + d * (T * t))) * (e + f * (T * t)))) * hi

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_03_05Rule011ThreeBinomialPowersExpansion with NeQ[b, 0] (numerically checked) -/
def rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9047
  description := "rubi01_01_03_05Rule011ThreeBinomialPowersExpansion with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#30"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩,
    ⟨hN, hE⟩⟩, ⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩, ⟨hN, hE⟩⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  have hi := K.mul_pow_neg_one hb
  convert (h1.const_mul (d * P.pow b (-1))).add (h2.const_mul ((b * c + -(a * d)) * P.pow b (-1))) using 1
  generalize P.pow b (-1) = Di at hi ⊢
  simp only [← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) (q - 1) = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z * (c + d * P.pow t n))) * hi

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p", "r"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ge (.int (-1)) (.var "q"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 18029
  description := "RUBI 1.1.3.5 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#31"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hD⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_one hv⟩⟩, ⟨hN, hE⟩⟩,
    ⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC⟩⟩, ⟨hN, hE⟩⟩⟩, fun Φ h1 h2 => ⟨Or.inl hD, ?_⟩⟩
  have hi := K.mul_pow_neg_one hD
  convert (h1.const_mul (b * P.pow (b * c + -(a * d)) (-1))).add
    ((h2.const_mul (d * P.pow (b * c + -(a * d)) (-1))).neg) using 1
  generalize P.pow (b * c + -(a * d)) (-1) = Di at hi ⊢
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) q = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z)) * hi

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
open OSR.Toolkit

theorem Section01_01_03_05.partial_fraction_linear_div_linear_mul (a b e f y R : ℝ) (hb : b ≠ 0) (hA : a+b*y ≠ 0) :
    (e+f*y)*((a+b*y)*R)⁻¹ =
    f*b⁻¹*R⁻¹ + (b*e-a*f)*b⁻¹*((a+b*y)*R)⁻¹ := by
  have h : (e+f*y)*(a+b*y)⁻¹ = f*b⁻¹ + (b*e-a*f)*b⁻¹*(a+b*y)⁻¹ := by
    generalize hbase : a+b*y = U at hA ⊢
    field_simp [hb, hA]
    linear_combination f*hbase
  simp only [mul_inv_rev]
  linear_combination R⁻¹*h

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 9506
  description := "RUBI 1.1.3.5 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#3"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
open OSR.Toolkit

theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.Holds .real := by
  refine SymbolicDerivative.two_integral_expansion_holds_with_definedness (I := FieldInterpretation.real) rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.body
    (rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.integrals[0]!).2 (rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.integrals[1]!).2
    (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1))))
    (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))
      (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hb0]
  · simp [Defined, eval, hm1, hb0]
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, Defined, eval, hm1] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, Defined, eval, hm1] at hw ⊢
    tauto
  · simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, eval, hm1]
    have hD := hF.self_of_nhds
    simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, Defined, eval, hm1] at hD
    obtain ⟨n, hn, _⟩ := hD.1
    simp only [hn] at hD ⊢
    have hA : env "a" + env "b" * t ^ n ≠ 0 := by
      tauto
    let y := t ^ n
    let R := FieldInterpretation.real.root (env "c" + env "d"*y) 2
    have h := Section01_01_03_05.partial_fraction_linear_div_linear_mul (env "a") (env "b") (env "e") (env "f") y R hb0 hA
    norm_num [y, R, mul_inv_rev] at h ⊢
    simp only [mul_comm] at h ⊢
    linear_combination h

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 600000 in
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.integrals
  refine scaled_rewriting_holds_of_pointwise_eq C _ Toolkit.binomialPowerPPlusQTimesBinomialPowerR Toolkit.quotientDByBPowerQ (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  have det := hcs (.eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  norm_num [Condition.Holds, Defined, eval] at hb hd det
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hr] at h0
  have neg := hcs (.gt (.int 0) (.var "p")) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  have ep := (I.toInt?_eq _ _).mp hp
  have hnP : p < 0 := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, ep] using neg)
  have sum : I.toInt? (env "p" + env "q") = some (p+q) :=
    (I.toInt?_eq _ _).mpr (by rw [ep, (I.toInt?_eq _ _).mp hq]; simp)
  norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq, hr, hnP] at h0
  have ha : env "a" + env "b" * t^n ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.quotientDByBPowerQ, Toolkit.quotientOfVariables, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined,
    IsDifferentiable, eval, Expr.varList, hn, hp, hq, hr, sum, Toolkit.toInt_neg_one, hb, hd, ha]
  all_goals try solve | grind -ring
  rw [Toolkit.mul_zpow_of_proportional_linears _ _ _ _ _ p q hb det ha, mul_assoc]

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_real_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.Holds .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_complex_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.Holds .complex :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.body rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.integrals
  refine scaled_rewriting_holds_of_pointwise_eq C _ Toolkit.productOfBinomialPowersQAndR Toolkit.aPowerP (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hr] at h0
  norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq, hr, hb] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.aPowerP, Toolkit.productOfBinomialPowersQAndR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined,
    IsDifferentiable, eval, Expr.varList, hn, hp, hq, hr, hb, mul_assoc]
  all_goals grind -ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_real_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.Holds .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_complex_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.Holds .complex :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 800000 in
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.conditions rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.body
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ Toolkit.productOfThreeBinomialPowersPQMinusOneR (.app2 .mul Toolkit.xPowerN Toolkit.productOfThreeBinomialPowersPQMinusOneR) (.var "c") (.var "d")
    (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hr] at h0
  have eq := (I.toInt?_eq _ _).mp hq
  have pos := hcs (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator])
  have hpos : 0 < q := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, eq] using pos)
  have read : I.toInt? (env "q" + -1) = some (q + -1) := (I.toInt?_eq _ _).mpr (by simp [eq])
  norm_num [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq, hr] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPQMinusOneR, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, IsDifferentiable,
    eval, Expr.varList, hn, hp, hq, hr, read]
  all_goals try solve | grind -ring
  rw [← Toolkit.zpow_pred_mul_self (env "c" + env "d" * t^n) q hpos.ne' (by omega)]
  ring

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_real_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.Holds .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_complex_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.Holds .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 600000 in
theorem Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} (C : DerivativeLaws I)
    (cs : List Condition) (hs : Condition.ne (.var "b") (.int 0) ∈ cs) :
    ReductionHolds I "x" cs Toolkit.productOfBinomialPowersPAndQTimesBinomial (Toolkit.linearRemainderCombinationOfIntegrals "a" "b" "e" "f") Toolkit.integrandsOfBinomialPowersPAndPPlusOne := by
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.productOfBinomialPowersKAndQ (.var "p")) (Toolkit.productOfBinomialPowersKAndQ (Toolkit.exponentPlusOne "p"))
    (Toolkit.linearRemainderAfterDivision "a" "b" "e" "f") (Toolkit.quotientOfVariables "b" "f") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs _ hs
  norm_num [Condition.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  norm_num [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hn, hp, hq, Toolkit.toInt_add_one hp, Toolkit.toInt_neg_one, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ p (by grind), Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "a") _ (env "e") (env "f") (t^n) hb]
  ring

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .real :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.real rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision])

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .complex :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.complex rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision])

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .real :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.real rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision])

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .complex :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.complex rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision])

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .real :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.real rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision])

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .complex :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.complex rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision])

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  rcases hr : intValue? (env "r") with _|jr
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hr] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0] at sourceW
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0]
    all_goals aesop

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative
open Filter Topology

theorem Section01_01_03_05.complex_zpow_add_one (x : ℂ) (k : ℤ) (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+1) = x^k*x := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by simp, zpow_natCast, zpow_natCast, pow_succ]

theorem Section01_01_03_05.complex_toInt_sub_one (k : ℤ) : FieldInterpretation.complex.toInt? ((k : ℂ) + -1) = some (k + -1) :=
  (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)

theorem Section01_01_03_05.complex_toInt_add_one (k : ℤ) : FieldInterpretation.complex.toInt? ((k : ℂ) + 1) = some (k + 1) :=
  (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.var "b") (.var "e"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "n") (.var "q")) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12160
  description := "RUBI 1.1.3.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative
open Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.complex.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    int_lt_of_interpretation_lt FieldInterpretation.complex_lt_ratCast_iff (by simpa using hpositive)
  have guard := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList,
    en, ep, eq, FieldInterpretation.toInt?_cast, Section01_01_03_05.complex_toInt_sub_one, Section01_01_03_05.complex_toInt_add_one, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Section01_01_03_05.complex_zpow_add_one _ p hU, ← zpow_pred_mul_self (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  have hy := zpow_pred_mul_self t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.complex.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.complex.toInt?_eq _ _).mp hq
  have guard := hcs (rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList,
    en, ep, eq, FieldInterpretation.toInt?_cast, Section01_01_03_05.complex_toInt_sub_one, Section01_01_03_05.complex_toInt_add_one, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [Section01_01_03_05.complex_zpow_add_one _ p hU, Section01_01_03_05.complex_zpow_add_one _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := zpow_pred_mul_self t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.complex.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[0]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    int_lt_of_interpretation_lt FieldInterpretation.complex_lt_ratCast_iff (by simpa using hpositive)
  have guard := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList,
    en, ep, eq, FieldInterpretation.toInt?_cast, Section01_01_03_05.complex_toInt_sub_one, Section01_01_03_05.complex_toInt_add_one, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Section01_01_03_05.complex_zpow_add_one _ p hU, ← zpow_pred_mul_self (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := zpow_pred_mul_self t n hnn ht
    rw [← hy]
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hnPred : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : FieldInterpretation.real.toInt? (env "n" + 1) = some (n + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : FieldInterpretation.real.toInt? (env "p" + -1) = some (p + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : FieldInterpretation.real.toInt? (env "p" + 1) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : FieldInterpretation.real.toInt? (env "p" + 1 + -1) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : FieldInterpretation.real.toInt? (env "q" + -1) = some (q + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : FieldInterpretation.real.toInt? (env "q" + 1) = some (q + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : FieldInterpretation.real.toInt? (env "q" + 1 + -1) = some q :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have hpositive := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[0]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq] at hpositive
  have hqpos : 0 < q := by exact_mod_cast hpositive
  have guard := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, ← Toolkit.real_zpow_add_neg_one_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
    rw [← hy]
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hnPred : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : FieldInterpretation.real.toInt? (env "n" + 1) = some (n + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : FieldInterpretation.real.toInt? (env "p" + -1) = some (p + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : FieldInterpretation.real.toInt? (env "p" + 1) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : FieldInterpretation.real.toInt? (env "p" + 1 + -1) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : FieldInterpretation.real.toInt? (env "q" + -1) = some (q + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : FieldInterpretation.real.toInt? (env "q" + 1) = some (q + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : FieldInterpretation.real.toInt? (env "q" + 1 + -1) = some q :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have guard := hcs (rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, Toolkit.real_zpow_succ_of _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hnPred : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : FieldInterpretation.real.toInt? (env "n" + 1) = some (n + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : FieldInterpretation.real.toInt? (env "p" + -1) = some (p + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : FieldInterpretation.real.toInt? (env "p" + 1) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : FieldInterpretation.real.toInt? (env "p" + 1 + -1) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : FieldInterpretation.real.toInt? (env "q" + -1) = some (q + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : FieldInterpretation.real.toInt? (env "q" + 1) = some (q + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : FieldInterpretation.real.toInt? (env "q" + 1 + -1) = some q :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have hpositive := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq] at hpositive
  have hqpos : 0 < q := by exact_mod_cast hpositive
  have guard := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, ← Toolkit.real_zpow_add_neg_one_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `(…)(e + f x^n) = e (…) + f x^n (…)`. -/
theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.conditions rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.body rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.result
      rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, Defined] at hw ⊢
      exact hw.1
    · filter_upwards [hF] with w hw
      simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, Defined] at hw ⊢
      exact ⟨⟨hw.2.2.2, hw.1.1⟩, hw.1.2⟩
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, Defined]
  · simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.result) = fun w => env "e" * Φ "I1" w + env "f" * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, eval]
    ring

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_real_integer_exponents : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.Holds .real := rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_complex_integer_exponents : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.Holds .complex :=
  rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals
  intro env hc t hF
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr] at h
  have hbc' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by rwa [← sub_eq_add_neg]
  have epp1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have eqp1 : intValue? (env "q" + 1) = some (kq + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq]; push_cast; ring)
  have ho0 : kp + 1 < 0 → kp < 0 := by omega
  have ho1 : kq + 1 < 0 → kq < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kp < 0 → env "a" + env "b" * w ^ kn ≠ 0) ∧
          (kq < 0 → env "c" + env "d" * w ^ kn ≠ 0) ∧ (kr < 0 → env "e" + env "f" * w ^ kn ≠ 0) :=
          by
    intro w h
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr, epp1, eqp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hbc']
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ kn) ^ kp *
        (env "c" + env "d" * t ^ kn) ^ (kq + 1) * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkkn, hkkp, hkkr, eqp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ kn) ^ (kp + 1) *
        (env "c" + env "d" * t ^ kn) ^ kq * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkkn, hkkq, hkkr, epp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result) = fun w => env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * (env "b" * env "c" - env "a" * env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body =
        (env "a" + env "b" * t ^ kn) ^ kp * (env "c" + env "d" * t ^ kn) ^ kq *
        (env "e" + env "f" * t ^ kn) ^ kr := by
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hA0, hC0, -⟩ := hD t hF.self_of_nhds
    have eX0 : (env "c" + env "d" * t ^ kn) ^ (kq + 1) = (env "c" + env "d" * t ^ kn) ^ (kq) *
        (env "c" + env "d" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          t ^ kn) (kq) 1 ((by by_cases hk : kq < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show kq + ((1 : ℕ) : ℤ) = kq + 1 by push_cast; ring] at this
    have eX1 : (env "a" + env "b" * t ^ kn) ^ (kp + 1) = (env "a" + env "b" * t ^ kn) ^ (kp) *
        (env "a" + env "b" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" *
          t ^ kn) (kp) 1 ((by by_cases hk : kp < 0; exacts [Or.inl (hA0 hk), Or.inr (by omega)]))
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * t ^ kn) ^ kp = G0
    generalize (env "c" + env "d" * t ^ kn) ^ kq = G1
    generalize (env "e" + env "f" * t ^ kn) ^ kr = G2
    generalize t ^ kn = G3
    field_simp
    ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals
  intro env hc t hF
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr] at h
  have hbc' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by rwa [← sub_eq_add_neg]
  have epp1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have eqp1 : intValue? (env "q" + 1) = some (kq + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq]; push_cast; ring)
  have ho0 : kp + 1 < 0 → kp < 0 := by omega
  have ho1 : kq + 1 < 0 → kq < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kp < 0 → env "a" + env "b" * w ^ kn ≠ 0) ∧
          (kq < 0 → env "c" + env "d" * w ^ kn ≠ 0) ∧ (kr < 0 → env "e" + env "f" * w ^ kn ≠ 0) :=
          by
    intro w h
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr, epp1, eqp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hbc']
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ kn) ^ kp *
        (env "c" + env "d" * t ^ kn) ^ (kq + 1) * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkkn, hkkp, hkkr, eqp1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ kn) ^ (kp + 1) *
        (env "c" + env "d" * t ^ kn) ^ kq * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkkn, hkkq, hkkr, epp1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result) = fun w => env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * (env "b" * env "c" - env "a" * env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body =
        (env "a" + env "b" * t ^ kn) ^ kp * (env "c" + env "d" * t ^ kn) ^ kq *
        (env "e" + env "f" * t ^ kn) ^ kr := by
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hA0, hC0, -⟩ := hD t hF.self_of_nhds
    have eX0 : (env "c" + env "d" * t ^ kn) ^ (kq + 1) = (env "c" + env "d" * t ^ kn) ^ (kq) *
        (env "c" + env "d" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          t ^ kn) (kq) 1 ((by by_cases hk : kq < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show kq + ((1 : ℕ) : ℤ) = kq + 1 by push_cast; ring] at this
    have eX1 : (env "a" + env "b" * t ^ kn) ^ (kp + 1) = (env "a" + env "b" * t ^ kn) ^ (kp) *
        (env "a" + env "b" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" *
          t ^ kn) (kp) 1 ((by by_cases hk : kp < 0; exacts [Or.inl (hA0 hk), Or.inr (by omega)]))
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * t ^ kn) ^ kp = G0
    generalize (env "c" + env "d" * t ^ kn) ^ kq = G1
    generalize (env "e" + env "f" * t ^ kn) ^ kr = G2
    generalize t ^ kn = G3
    field_simp
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.conditions rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.body
      rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.result rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting])
  have hmn : env "mn" = -env "n" := by simpa [Condition.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkr] at h
  have hq := Toolkit.eq_intCast_of_toInt hkq
  have knq : I.toInt? (env "n" * env "q") = some (n * q) := T _ _ (by rw [hn, hq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.body →
      (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1 hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have hflip : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0 →
      env "d" + env "c" * w ^ n ≠ 0 := by
    intro w hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  have hpow : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → w ^ (n * q) ≠ 0 := by
    intro w hw
    rcases hw with hw | rfl
    · exact zpow_ne_zero _ hw
    · simp
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knq, Toolkit.toInt_neg_one]
    have hw' : n < 0 → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwq : n * q < 0 → w ≠ 0 := fun hnq => h0.resolve_right (fun h => by subst h; simp at hnq)
    exact ⟨⟨⟨⟨hw', h2⟩, hw', fun hq0 => hflip w h0 (h4 hq0)⟩, hw', h5⟩, hwq, hpow w h0⟩
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined]
  · simp only [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨h0, -, -, -⟩ := hD t hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, eval, hkn, hkp, hkq, hkr, kmn, knq, Toolkit.toInt_neg_one]
    rw [show env "c" + env "d" * (t ^ n)⁻¹ = env "c" + env "d" * t ^ (-n) by rw [zpow_neg],
      Toolkit.add_mul_zpow_neg_zpow_flip t (env "c") (env "d") n q h0]
    ring

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.Holds .real :=
  rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.Holds .complex :=
  rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.conditions rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.body
      rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.result rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting])
  have hmn : env "mn" = -env "n" := by simpa [Condition.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkr] at h
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hr := Toolkit.eq_intCast_of_toInt hkr
  have knpr : I.toInt? (env "n" * (env "p" + env "r")) = some (n * (p + r)) :=
    T _ _ (by rw [hn, hp, hr]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.body →
      (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1 hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have bflip : ∀ w a b : 𝕜, (w ≠ 0 ∨ n = 0) → a + b * w ^ n ≠ 0 → b + a * (w ^ n)⁻¹ ≠ 0 := by
    intro w a b hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp at h1
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knpr, kmn', Toolkit.toInt_neg_one]
    have hw'' : 0 < n → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwp : n * (p + r) < 0 → w ≠ 0 := fun h => h0.resolve_right (fun hn => by subst hn; simp at h)
    exact ⟨⟨⟨hwp, hw'', fun hp0 => bflip w _ _ h0 (h2 hp0)⟩, hw'', h4⟩, hw'',
      fun hr0 => bflip w _ _ h0 (h5 hr0)⟩
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined]
  · simp only [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, eval, hkn, hkp, hkq, hkr, kmn, kmn', knpr, Toolkit.toInt_neg_one]
    obtain ⟨h0, -, -, -⟩ := hD t hF.self_of_nhds
    rw [Toolkit.add_mul_zpow_zpow_flip t (env "a") (env "b") n p h0, Toolkit.add_mul_zpow_zpow_flip t (env "e") (env "f") n r h0]
    simp only [zpow_neg]
    rcases h0 with ht | rfl
    · rw [mul_add, zpow_add₀ ht]; ring
    · simp

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.Holds .real :=
  rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.Holds .complex :=
  rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.5 #30** with `b ≠ 0`, `p < 0` and `q > 0`: `d (a + b xⁿ) + (b c - a d) = b (c + d xⁿ)`. -/
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_p := hc (.gt (.int 0) (.var "p")) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate])
  have hg_q := hc (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hi0 : i < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_p
    rw [h_p] at hg_p
    have h' : I.lt ((i : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_p
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "p" + 1) = some (i + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "q" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2' : I.toInt? (env "q" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (i < 0 → (env "a" + env "b" * w ^ j) ≠ 0) ∧ (k < 0 → (env "c" + env "d" * w ^ j) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      obtain ⟨hj, hi, hk, hl⟩ := hw'
      exact ⟨⟨⟨hj, fun h => hi (by omega)⟩, hj, fun h => absurd h (by omega)⟩, hj, hl⟩
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      obtain ⟨hj, hi, hk, hl⟩ := hw'
      exact ⟨⟨⟨hj, fun h => hi (by omega)⟩, hj, fun h => absurd h (by omega)⟩, hj, hl⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      exact hb0
  · simp only [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ (i + 1) * (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "e" + env "f" * t ^ j) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ j) ^ i * (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "e" + env "f" * t ^ j) ^ l) t := by
      convert hΦ2 using 1
      simp [eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body = (env "a" + env "b" * t ^ j) ^ i * (env "c" + env "d" * t ^ j) ^ k * (env "e" + env "f" * t ^ j) ^ l := by
      simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, eval, hk_n, hk_p, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.result) =
        fun w => env "d" * (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" + -1 * env "a" * env "d") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hX : (env "a" + env "b" * t ^ j) ^ (i + 1) = (env "a" + env "b" * t ^ j) ^ i * (env "a" + env "b" * t ^ j) := Toolkit.zpow_add_one_of _ _ (Or.inl (ht.2.1 (by omega)))
    have hZ : (env "c" + env "d" * t ^ j) ^ k = (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "c" + env "d" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hX, hZ]
    have hb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "a" + env "b" * t ^ j) ^ i = X
    generalize (env "c" + env "d" * t ^ j) ^ (k - 1) = Z
    generalize (env "e" + env "f" * t ^ j) ^ l = Y
    generalize (env "b")⁻¹ = bi at hb ⊢
    linear_combination (X * Z * Y * (env "c" + env "d" * t ^ j)) * hb

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.Holds .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.Holds .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.5 #1: rewriting as the same integral. -/
theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.conditions
      rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.body rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.result
      rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_real : rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_complex : rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.3.5 #39: rewriting as the same integral. -/
theorem rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.conditions
      rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.body rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.result
      rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_real : rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_complex : rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #3: `e + f x^n = f / b (a + b x^n) + (e - a f / b)`. -/
theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.conditions
      rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.body
      rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.result rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, ⟨-, hR⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ I.root (c + d * P.pow x n) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => by simpa using K.ne_zero _ _ h
  obtain ⟨hA0, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hN, hR⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hN, hR⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (f * b⁻¹)).add (h2.const_mul ((b * e + -(a * f)) * b⁻¹)) using 1
  generalize I.root (c + d * P.pow t n) 2 = R at hR0 ⊢
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #6: raising the exponent of `a + b x^n`. -/
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.body
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, ⟨⟨ha, hb⟩, hn0⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hC.self_of_nhds)).const_mul
    ((a * f + -(b * e)) * (a * b * n * (p + 1))⁻¹)).add (h1.const_mul ((a * b * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-1) hC0
    (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * P.pow t n) p = U, P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #30: one factor `c + d x^n` is distributed. -/
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.conditions
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.body
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.integrals := by
  intro env _ t hF
  simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (c)).add (h2.const_mul (d)) using 1
  rw [K.pow_eq_pow_mul_zpow (-1) hC0 (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * P.pow t n) q = U
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #6: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.body
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #7: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions
      rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.body
      rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.result rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex : rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #8: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions
      rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.body
      rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #31 with `b = 0`: the constant factor `a^p`. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.conditions
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.body
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, rfl⟩ := hcs
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  refine ⟨by tauto, fun Φ h1 => ⟨hA.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow a p) using 1
  ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_real : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_complex : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex

omit [CharZero 𝕜] in
/-- Release #14: the substitution `u = 1 / x`. -/
theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.conditions rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.body
      rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.result rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.integrals rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have hE' := near hE.self_of_nhds
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  push_cast at i1
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_real : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_complex : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #31 with proportional factors: at `a = b = -1`, `c = d = e = 1`, `f = 0`, `n = 1`, `r = 1`,
`p = -1`, `q = -3/2` and `x = 1` the integrand is defined, but the integral contains
`(-1 - x)^(-5/2)`. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_not_holds_real : ¬rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c :=
    by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have hp : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨⟨hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inr ⟨by linarith, -1, by norm_num⟩⟩,
      hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inl (by linarith)⟩,
      hp.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_not_holds_complex : ¬rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsForAllExponents .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h2 : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + x ∈ Complex.slitPlane :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨⟨h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inr
      ⟨fun h0 => Complex.slitPlane_ne_zero h (by linear_combination -h0), -1, by norm_num⟩⟩,
      h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inl h⟩, h1.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff])
    (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion_holds_complex : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion, rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion_holds_real : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion, rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion_holds_real_integer_exponents : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion, rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_complex_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_real_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_complex_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_real_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_complex_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_real_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.conditions rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.body rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.result rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨-, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hn1 : I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (a + b * P.pow x n) 2 * h)
  refine ⟨⟨⟨⟨H8, H10⟩, ⟨H8, H12⟩, hn1⟩, ⟨⟨H8, H10⟩, H8, H12⟩, H13⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : I.root (a + b
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (c + d * P.pow x n) 2 * h)
  have hs1 := L.root_sq _ H10
  generalize P.pow x n = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(X1 * b) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_real : rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_complex : rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

