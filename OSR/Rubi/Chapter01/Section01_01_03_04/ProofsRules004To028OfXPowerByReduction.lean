module

public import OSR.Rubi.Chapter01.Section01_01_03.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.SymDeriv
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy with NeQ[Multiply[b, e, Add[m, Multiply[n, Add[p, 1]], 1]], 0]; NeQ[Multiply[b, Add[m, Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)]
  priority := 9064
  description := "rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy with NeQ[Multiply[b, e, Add[m, Multiply[n, Add[p, 1]], 1]], 0]; NeQ[Multiply[b, Add[m, Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#24"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.body
      rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨⟨hb, he⟩, hQ⟩, -, -⟩ := hcs
  obtain ⟨⟨hE, hN, hA⟩, -⟩ := hF
  have hE0 := hE.self_of_nhds; have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEn := K.ne_zero _ _ hE0; have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0
  refine ⟨⟨hE, hN, hA⟩, fun Φ hΦ => ⟨⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, hN,
    hA.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hb, he⟩, hQ⟩⟩, Or.inl ⟨hb, hQ⟩⟩, ?_⟩⟩
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hb he) hQ)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hb hQ)
  convert ((((K.hasDerivAt_const_mul_pow_sub_one (K.defined_add_one hE0)).const_mul d).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 (K.defined_add_one hA0))).mul_const
      (P.pow (b * e * (m + n * (p + 1) + 1)) (-1))).add
    (hΦ.const_mul ((b * c * (m + n * (p + 1) + 1) + -(a * d * (m + 1))) *
      P.pow (b * (m + n * (p + 1) + 1)) (-1))) using 1
  generalize P.pow (b * e * (m + n * (p + 1) + 1)) (-1) = Di1 at hi1 ⊢
  generalize P.pow (b * (m + n * (p + 1) + 1)) (-1) = Di2 at hi2 ⊢
  simp only [add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one m hEn, K.pow_add_one p hAn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (e * t) m = U, P.pow (a + b * (P.pow t (n - 1) * t)) p = W
  generalize P.pow t (n - 1) = T
  linear_combination (-(d * U * W * ((m + 1) * a + b * (T * t) * (m + n * (p + 1) + 1))) * Di2) * hi1 +
    (d * U * W * ((m + 1) * a + b * (T * t) * (m + n * (p + 1) + 1)) * e * Di1 -
      U * W * (c + d * (T * t))) * hi2

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_real : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_complex : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "m") (.int 1))) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "p", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12183
  description := "RUBI 1.1.3.4 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#27"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨k, hk⟩, -, -, -, ⟨ha, he⟩, hm1⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  have hmn : ∀ v, P.powDefined (e * v) m → P.powDefined (e * v) (m + n) := fun v hv =>
    K.defined_of_eq_add_int k hv (by rw [hn])
  have hPen : P.pow e n = e ^ k := by rw [hn, K.pow_int]
  have hPne : P.pow e n ≠ 0 := by rw [hPen]; exact zpow_ne_zero k he
  have hEnd : P.powDefined e n := by rw [hn]; exact K.int_defined e k he
  refine ⟨⟨⟨hE.mono hmn, hX, hA⟩, hX⟩, fun Φ h1 => ⟨⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, hX,
    hA.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨ha, he⟩, hm1⟩⟩, hEnd,
    Or.inl ⟨⟨ha, hPne⟩, hm1⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero ha he) hm1)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero ha hPne) hm1)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (K.defined_add_one hE0)
    ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial_pow_sub_one hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert (((hP1.const_mul (P.pow c 2)).mul hB).mul_const (P.pow (a * e * (m + 1)) (-1))).add
    ((h1.const_mul (P.pow (a * P.pow e n * (m + 1)) (-1))).neg) using 1
  generalize P.pow (a * e * (m + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (a * P.pow e n * (m + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_eq_pow_mul_zpow k hEt (show m + n = m + (k : 𝕜) by rw [hn]), K.pow_add_one m hEt, K.pow_add_one p hAn]
  rw [hPen] at hi2
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  have hPX : P.pow t n = t ^ k := by rw [hn, K.pow_int]
  rw [hPX] at hY ⊢
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two, mul_zpow] at hi2 ⊢
  generalize e ^ k = ek, t ^ k = X at *
  linear_combination
    (-(c ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * ek * D2)) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) + c ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * e * D1) * hi2 +
    (-(c ^ 2 * E * Z * e * D1 * (p + 1) * b * n)) * hY

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_real : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12162
  description := "RUBI 1.1.3.4 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:28" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#28"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨k, hk⟩, -, -, ⟨⟨⟨ha, hb2⟩, he⟩, hn0⟩, hp1⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  refine ⟨⟨⟨hE, hX, hA.mono fun v hv => K.defined_add_one hv⟩, hX⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, hX, hA.mono fun v hv => K.defined_add_one hv⟩,
      Or.inl ⟨⟨⟨⟨ha, hb2⟩, he⟩, hn0⟩, hp1⟩⟩, Or.inl ⟨⟨⟨ha, hb2⟩, hn0⟩, hp1⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb2) he) hn0) hp1)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb2) hn0) hp1)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (K.defined_add_one hE0)
    ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial_pow_sub_one hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert ((((hP1.const_mul (P.pow (b * c + -(a * d)) 2)).mul hB).mul_const
      (P.pow (a * P.pow b 2 * e * n * (p + 1)) (-1))).neg).add
    (h1.const_mul (P.pow (a * P.pow b 2 * n * (p + 1)) (-1))) using 1
  generalize P.pow (a * P.pow b 2 * e * n * (p + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (a * P.pow b 2 * n * (p + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hEt, K.pow_add_one p hAn]
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two] at hi1 hi2 ⊢
  generalize P.pow t n = X at *
  linear_combination
    ((b * c - a * d) ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * D2) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) -
      (b * c - a * d) ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * e * D1) * hi2 +
    ((b * c - a * d) ^ 2 * E * Z * e * D1 * (p + 1) * b * n) * hY

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_real : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The denominator condition shared by the strengthened and derived rules. -/
def rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator : Condition :=
  .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e"))
    (.app2 .add (.var "m") (.int 1))) (.int 0)

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI 1.1.3.4 #27 without its order conditions, for integer `n`. -/
def rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder : CalculusRule :=
  { rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate with
    id := "integration.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder"
    conditions := [.int (.var "n"), rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #27 for an integer exponent n" }

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.conditions rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.body
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.result rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, ⟨ha, he⟩, hm1⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  have hmn : ∀ v, P.powDefined (e * v) m → P.powDefined (e * v) (m + n) := fun v hv =>
    K.defined_of_eq_add_int k hv (by rw [hn])
  have hPen : P.pow e n = e ^ k := by rw [hn, K.pow_int]
  have hPne : P.pow e n ≠ 0 := by rw [hPen]; exact zpow_ne_zero k he
  have hEnd : P.powDefined e n := by rw [hn]; exact K.int_defined e k he
  refine ⟨⟨⟨hE.mono hmn, hX, hA⟩, hX⟩, fun Φ h1 => ⟨⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, hX,
    hA.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨ha, he⟩, hm1⟩⟩, hEnd,
    Or.inl ⟨⟨ha, hPne⟩, hm1⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero ha he) hm1)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero ha hPne) hm1)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (K.defined_add_one hE0)
    ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial_pow_sub_one hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert (((hP1.const_mul (P.pow c 2)).mul hB).mul_const (P.pow (a * e * (m + 1)) (-1))).add
    ((h1.const_mul (P.pow (a * P.pow e n * (m + 1)) (-1))).neg) using 1
  generalize P.pow (a * e * (m + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (a * P.pow e n * (m + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_eq_pow_mul_zpow k hEt (show m + n = m + (k : 𝕜) by rw [hn]), K.pow_add_one m hEt, K.pow_add_one p hAn]
  rw [hPen] at hi2
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  have hPX : P.pow t n = t ^ k := by rw [hn, K.pow_int]
  rw [hPX] at hY ⊢
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two, mul_zpow] at hi2 ⊢
  generalize e ^ k = ek, t ^ k = X at *
  linear_combination
    (-(c ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * ek * D2)) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) + c ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * e * D1) * hi2 +
    (-(c ^ 2 * E * Z * e * D1 * (p + 1) * b * n)) * hY

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The denominator condition shared by the RUBI variant and its order-free generalization. -/
def rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator : Condition :=
  .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a")
    (.pow (.var "b") (.int 2))) (.var "e")) (.var "n"))
    (.app2 .add (.var "p") (.int 1))) (.int 0)

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI 1.1.3.4 #28 without its order conditions, for integer `n`. -/
def rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder : CalculusRule :=
  { rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate with
    id := "integration.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder"
    conditions := [.int (.var "n"), rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #28 for an integer exponent n" }

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.conditions rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.body
      rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.result rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, ⟨⟨⟨ha, hb2⟩, he⟩, hn0⟩, hp1⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  refine ⟨⟨⟨hE, hX, hA.mono fun v hv => K.defined_add_one hv⟩, hX⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, hX, hA.mono fun v hv => K.defined_add_one hv⟩,
      Or.inl ⟨⟨⟨⟨ha, hb2⟩, he⟩, hn0⟩, hp1⟩⟩, Or.inl ⟨⟨⟨ha, hb2⟩, hn0⟩, hp1⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb2) he) hn0) hp1)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb2) hn0) hp1)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (K.defined_add_one hE0)
    ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial_pow_sub_one hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert ((((hP1.const_mul (P.pow (b * c + -(a * d)) 2)).mul hB).mul_const
      (P.pow (a * P.pow b 2 * e * n * (p + 1)) (-1))).neg).add
    (h1.const_mul (P.pow (a * P.pow b 2 * n * (p + 1)) (-1))) using 1
  generalize P.pow (a * P.pow b 2 * e * n * (p + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (a * P.pow b 2 * n * (p + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hEt, K.pow_add_one p hAn]
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two] at hi1 hi2 ⊢
  generalize P.pow t n = X at *
  linear_combination
    ((b * c - a * d) ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * D2) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) -
      (b * c - a * d) ^ 2 * E * Z * ((m + 1) * (a + b * X) + (p + 1) * b * n * X) * e * D1) * hi2 +
    ((b * c - a * d) ^ 2 * E * Z * e * D1 * (p + 1) * b * n) * hY

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 600000 in
theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision.conditions Toolkit.exPowerMTimesBinomialPowerPTimesBinomial
    rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision.result Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.exPowerMTimesBinomialPower (.var "p")) (Toolkit.exPowerMTimesBinomialPower (Toolkit.exponentPlusOne "p"))
    (Toolkit.linearRemainderAfterDivision "a" "b" "c" "d") (Toolkit.quotientOfVariables "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [Toolkit.exPowerMTimesBinomialPowerPTimesBinomial, Toolkit.exPowerMTimesBinomialPower, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [Toolkit.exPowerMTimesBinomialPowerPTimesBinomial, Toolkit.exPowerMTimesBinomialPower, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [Toolkit.exPowerMTimesBinomialPowerPTimesBinomial, Toolkit.exPowerMTimesBinomialPower, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  norm_num [Toolkit.exPowerMTimesBinomialPowerPTimesBinomial, Toolkit.exPowerMTimesBinomialPower, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [Toolkit.exPowerMTimesBinomialPowerPTimesBinomial, Toolkit.exPowerMTimesBinomialPower, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hm, hn, hp, Toolkit.toInt_add_one hp, Toolkit.toInt_neg_one, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ p (by grind), Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "a") _ (env "c") (env "d") (t^n) hb]
  ring

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_real_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision.Holds .real :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_complex_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision.Holds .complex :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.Holds .real :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.Holds .complex :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "d", "e", "m", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5040
  description := "RUBI 1.1.3.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#15"

/-- integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.pow (.var "e") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.gt (.int 0) (.var "n")),
    .or (.gt (.var "n") (.int 0)) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.var "n")),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18661
  description := "RUBI 1.1.3.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#16"

/-- integration.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19653
  description := "RUBI 1.1.3.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:9" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#9"

/-- rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, e, Add[m, Multiply[n, Add[p, 1]], 1]], 0]; NeQ[Multiply[b1, b2, Add[m, Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  independent := ["a1", "b1", "a2", "b2", "c", "d", "e", "m", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)]
  priority := 9032
  description := "rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, e, Add[m, Multiply[n, Add[p, 1]], 1]], 0]; NeQ[Multiply[b1, b2, Add[m, Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#25"

/-- rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction with NeQ[Multiply[a, b, e, Add[m, 1]], 0]; NeQ[b, 0] (numerically checked) -/
def rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9046
  description := "rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction with NeQ[Multiply[a, b, e, Add[m, 1]], 0]; NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#17"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- RUBI 1.1.3.4 #15 with its denominator required to be nonzero. -/
theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hd : env "a1" * env "a2" * env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2"))
      (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcoef : env "a1" * env "a2" * env "d" * (env "m" + 1) +
      -1 * env "b1" * env "b2" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2"))
      (.var "d")) (.app2 .add (.var "m") (.int 1)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2"))
        (.var "c")) (.app2 .add (.app2 .add (.var "m")
        (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0))
      (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hhalf : env "non2" = env "n" * (2 : K)⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
      (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    have h' : (2 : K) ≠ 0 ∧ env "non2" = env "n" * (2 : K)⁻¹ := by
      simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] using h
    exact h'.2
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkr : I.toInt? (env "non2") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkr] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hr : env "non2" = (k : K) := (I.toInt?_eq _ _).1 hkr
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hj : n = 2 * k := by
    have hcast : (n : K) = 2 * (k : K) := by
      rw [hr, hn] at hhalf
      calc
        (n : K) = 2 * ((n : K) * 2⁻¹) := by field_simp
        _ = 2 * (k : K) := by rw [← hhalf]
    exact_mod_cast hcast
  have hExp : I.toInt? (env "n" * (2 : K)⁻¹) = some k :=
    (I.toInt?_eq _ _).2 (by rw [hn, hj]; push_cast; field_simp)
  have hkm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body →
      (m < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (k < 0 → w ≠ 0) ∧
      (p < 0 → env "a1" + env "b1" * w ^ k ≠ 0) ∧
      (p < 0 → env "a2" + env "b2" * w ^ k ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkm, hkr, hkn, hkp] at h
    tauto
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body →
      Defined I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
    intro w h
    obtain ⟨he, hx, hu, hv⟩ := hD w h
    have htwo : (2 : K) ≠ 0 := by norm_num
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkm1, hExp, hkp1, Toolkit.toInt_neg_one, hd, htwo]
    exact ⟨⟨fun h => he (by omega), hx, fun h => hu (by omega)⟩,
      hx, fun h => hv (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result =
      env "c" * (env "e" * w) ^ (m + 1) * (env "a1" + env "b1" * w ^ k) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ k) ^ (p + 1) *
        (env "a1" * env "a2" * env "e" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hkm1, hExp, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body =
      (env "e" * t) ^ m * (env "a1" + env "b1" * t ^ k) ^ p *
        (env "a2" + env "b2" * t ^ k) ^ p * (env "c" + env "d" * t ^ (2 * k)) := by
      simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hkm, hkr, hkn, hkp, hj]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result) =
      fun w => env "c" * (env "e" * w) ^ (m + 1) * (env "a1" + env "b1" * w ^ k) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ k) ^ (p + 1) *
        (env "a1" * env "a2" * env "e" * (env "m" + 1))⁻¹ from funext hE]
    have he : env "e" * t ≠ 0 ∨ 0 ≤ m := by
      by_cases h : m < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + 1 := he.imp_right (by omega)
    have hu1 : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ p + 1 := hu.imp_right (by omega)
    have hv1 : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ p + 1 := hv.imp_right (by omega)
    have hkey : (k : K) * t ^ (k - 1) * t = (k : K) * t ^ k := by
      rcases em (k = 0) with hk | hk
      · subst hk; simp
      · have h' : t ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hk' : k < 0
          · exact Or.inl (ht.2.1 hk')
          · exact Or.inr (by omega)
        rw [show t ^ k = t ^ (k - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU := ((hasDerivAt_zpow k t hx).const_mul (env "b1")).const_add (env "a1")
    have hV := ((hasDerivAt_zpow k t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "c")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hv1) hV)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ he, Toolkit.zpow_add_one_of _ _ hu, Toolkit.zpow_add_one_of _ _ hv, Toolkit.zpow_two_mul_eq_mul_self _ _ hx]
    generalize (env "e" * t) ^ m = E
    generalize (env "a1" + env "b1" * t ^ k) ^ p = U
    generalize (env "a2" + env "b2" * t ^ k) ^ p = V
    generalize t ^ (k - 1) = R at hkey ⊢
    generalize t ^ k = T at hkey ⊢
    rw [hm, hn, hp, hj] at hcoef
    rw [hm] at hd ⊢
    push_cast at hcoef hd ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      (env "c" * (p + 1) * E * U * V * env "e" * env "b1" * (env "a2" + env "b2" * T)) * hkey +
      (env "c" * (p + 1) * E * U * V * env "e" * (env "a1" + env "b1" * T) * env "b2") * hkey +
      (env "c" * E * U * V * env "e" * T * ((m + 1) + (p + 1) * k)) * hcross -
      (E * U * V * env "e" * T * T) * hcoef

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Nonzero denominator condition for the derived rule. -/
def Section01_01_03_04.conditionAETimesMPlusOneNonzero : Condition :=
  .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e"))
    (.app2 .add (.var "m") (.int 1))) (.int 0)

/-- Exponent relation required by the integration identity. -/
def Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero : Condition :=
  .eq (.app2 .add (.app2 .add (.var "m")
    (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)

/-- A derived rule preserving the expressions and matching constraints. -/
def rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder : CalculusRule :=
  { rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate with
    id := "integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder"
    conditions := [Section01_01_03_04.conditionAETimesMPlusOneNonzero, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero]
    description := "Order-free generalization of RUBI 1.1.3.4 #16" }

/-- The strengthened rule's conditions imply both derived conditions. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_conditions_imply_conditions_without_order (I : FieldInterpretation K) (env : String → K)
    (h : ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions, c.Holds I env) :
    ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.conditions, c.Holds I env := by
  intro c hc
  simp only [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h Section01_01_03_04.conditionAETimesMPlusOneNonzero (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero])
  · exact h Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero])

/-- RUBI 1.1.3.4 #16 with nonzero denominator. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions (I : FieldInterpretation K) (cs : List Condition)
    (hdmem : Section01_01_03_04.conditionAETimesMPlusOneNonzero ∈ cs)
    (hemem : Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero ∈ cs) :
    ReductionHolds I "x" cs rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "a" * env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc Section01_01_03_04.conditionAETimesMPlusOneNonzero hdmem
    simpa [Section01_01_03_04.conditionAETimesMPlusOneNonzero, Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    intro h
    apply hd
    rw [h]
    ring
  have hexp : env "m" + env "n" * (env "p" + 1) + 1 = 0 := by
    have h := hc Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero hemem
    simpa [Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero, Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hen : env "e" ^ n ≠ 0 := zpow_ne_zero _ he
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body →
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [Defined, eval, hkmn, hkn, hkp, he]
    exact ⟨fun h => by by_cases hn : n < 0 <;> first | exact hn0 hn | exact hm0 (by omega),
      hn0, hp0⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hd, he, hen]
    exact ⟨fun h => hm0 (by omega), hn0, fun h => hp0 (by omega)⟩
  · simp only [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result =
      env "c" * (env "e" * w) ^ (m + 1) * (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "e" * (env "m" + 1))⁻¹ + env "d" * (env "e" ^ n)⁻¹ * Φ "I1" w := by
      intro w
      simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body =
      (env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "c" + env "d" * t ^ n) := by
      simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result) = fun w =>
      env "c" * (env "e" * w) ^ (m + 1) * (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "e" * (env "m" + 1))⁻¹ + env "d" * (env "e" ^ n)⁻¹ * Φ "I1" w from funext hE]
    have hI : HasDerivAt (Φ "I1")
      ((env "e" * t) ^ (m + n) * (env "a" + env "b" * t ^ n) ^ p) t := by
      simpa [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, hkmn, hkn, hkp] using hΦ
    have he0 : env "e" * t ≠ 0 ∨ 0 ≤ m := by
      by_cases h : m < 0
      · exact Or.inl (mul_ne_zero he (ht.1 h))
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + 1 := he0.imp_right (by omega)
    have hu1 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := hu.imp_right (by omega)
    have hkey : (n : K) * t ^ (n - 1) * t = (n : K) * t ^ n := by
      rcases em (n = 0) with hn0 | hn0
      · subst hn0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases hn' : n < 0
          · exact Or.inl (ht.2.1 hn')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hscale : (env "e" * t) ^ (m + n) * (env "e" ^ n)⁻¹ =
        (env "e" * t) ^ m * t ^ n := by
      rw [mul_zpow, mul_zpow, zpow_add₀ he]
      by_cases ht0 : t = 0
      · have hm0 : 0 ≤ m := by by_contra h; exact ht.1 (by omega) ht0
        have hn0 : 0 ≤ n := by by_contra h; exact ht.2.1 (by omega) ht0
        lift m to ℕ using hm0
        lift n to ℕ using hn0
        rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
        field_simp
        simp only [zpow_natCast]
      · rw [zpow_add₀ ht0]
        field_simp
    have hI' : HasDerivAt (fun w => env "d" * (env "e" ^ n)⁻¹ * Φ "I1" w)
        (env "d" * ((env "e" * t) ^ m * t ^ n) * (env "a" + env "b" * t ^ n) ^ p) t := by
      convert hI.const_mul (env "d" * (env "e" ^ n)⁻¹) using 1
      rw [← hscale]
      ring
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "c")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul_const _).add
      hI').congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ he0, Toolkit.zpow_add_one_of _ _ hu]
    generalize (env "e" * t) ^ m = E
    generalize (env "a" + env "b" * t ^ n) ^ p = U
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    rw [hm, hn, hp] at hexp
    rw [hm] at hd ⊢
    push_cast at hd hexp ⊢
    rw [← eq_sub_iff_add_eq]
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      (env "c" * E * U * env "e" * env "b" * (p + 1)) * hkey +
      (env "c" * E * U * env "e" * env "b" * T) * hexp

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    ReductionHolds I "x" rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions I _
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero])
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero])

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_holds_real_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.Holds .real :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.real _
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder]) (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.Holds .complex :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.complex _
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder]) (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .real :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The polynomial identity underlying RUBI 1.1.3.4 #27. -/
theorem rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReduction_coefficient_identity {K : Type} [CommRing K]
    (a b c d m n p x : K) :
    c ^ 2 * ((m + 1) * (a + b * x) + b * n * (p + 1) * x) -
      x * (b * c ^ 2 * n * (p + 1) + c * (b * c - 2 * a * d) * (m + 1) -
        a * (m + 1) * d ^ 2 * x) = a * (m + 1) * (c + d * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- A derived rule with the same expressions and matching constraints. -/
def rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder : CalculusRule :=
  { rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate with
    id := "integration.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder"
    conditions := [rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #27" }

/-- The strengthened rule's conditions imply the generalized conditions. -/
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_conditions_imply_conditions_without_order (I : FieldInterpretation K) (env : String → K)
    (h : ∀ c ∈ rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions, c.Holds I env) :
    ∀ c ∈ rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions, c.Holds I env := by
  intro c hc
  have hmem : c = rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator := by
    simpa [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder] using hc
  subst c
  exact h rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator])

/-- RUBI 1.1.3.4 #27 with nonzero denominator. -/
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition (I : FieldInterpretation K) (cs : List Condition)
    (hmem : rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator ∈ cs) :
    ReductionHolds I "x" cs rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "a" * env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator hmem
    simpa [rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator, Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    intro h
    apply hd
    rw [h]
    ring
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkm, Toolkit.toInt_two] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkn, Toolkit.toInt_two] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hen : env "e" ^ n ≠ 0 := zpow_ne_zero _ he
  have ha : env "a" ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have hmne : env "m" + 1 ≠ 0 := right_ne_zero_of_mul hd
  have hd2 : env "a" * env "e" ^ n * (env "m" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero ha hen) hmne
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body →
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkm, hkn, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [Defined, eval, hkmn, hkn, hkp, he, Toolkit.toInt_two]
    exact ⟨⟨fun h => by by_cases hn : n < 0 <;> first | exact hn0 hn | exact hm0 (by omega),
      hn0, hp0⟩, hn0⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he, hd2]
    exact ⟨fun h => hm0 (by omega), hn0, fun h => hp0 (by omega)⟩
  · simp only [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result =
      env "c" ^ 2 * (env "e" * w) ^ (m + 1) * (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "e" * (env "m" + 1))⁻¹ -
        (env "a" * env "e" ^ n * (env "m" + 1))⁻¹ * Φ "I1" w := by
      intro w
      simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, sub_eq_add_neg]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body =
      (env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "c" + env "d" * t ^ n) ^ 2 := by
      simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, hkm, hkn, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result) = fun w =>
      env "c" ^ 2 * (env "e" * w) ^ (m + 1) * (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "e" * (env "m" + 1))⁻¹ -
        (env "a" * env "e" ^ n * (env "m" + 1))⁻¹ * Φ "I1" w from funext hE]
    have hI : HasDerivAt (Φ "I1")
      ((env "e" * t) ^ (m + n) * (env "a" + env "b" * t ^ n) ^ p *
        (env "b" * env "c" ^ 2 * env "n" * (env "p" + 1) +
          env "c" * (env "b" * env "c" - 2 * env "a" * env "d") * (env "m" + 1) -
          env "a" * (env "m" + 1) * env "d" ^ 2 * t ^ n)) t := by
      simpa [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, hkmn, hkn, hkp, Toolkit.toInt_two, sub_eq_add_neg] using hΦ
    have he0 : env "e" * t ≠ 0 ∨ 0 ≤ m := by
      by_cases h : m < 0
      · exact Or.inl (mul_ne_zero he (ht.1 h))
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + 1 := he0.imp_right (by omega)
    have hu1 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := hu.imp_right (by omega)
    have hkey : (n : K) * t ^ (n - 1) * t = (n : K) * t ^ n := by
      rcases em (n = 0) with hn0 | hn0
      · subst hn0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases hn' : n < 0
          · exact Or.inl (ht.2.1 hn')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hscale : (env "e" * t) ^ (m + n) * (env "e" ^ n)⁻¹ =
        (env "e" * t) ^ m * t ^ n := by
      rw [mul_zpow, mul_zpow, zpow_add₀ he]
      by_cases ht0 : t = 0
      · have hm0 : 0 ≤ m := by by_contra h; exact ht.1 (by omega) ht0
        have hn0 : 0 ≤ n := by by_contra h; exact ht.2.1 (by omega) ht0
        lift m to ℕ using hm0
        lift n to ℕ using hn0
        rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
        field_simp
        simp only [zpow_natCast]
      · rw [zpow_add₀ ht0]
        field_simp
    have hI' : HasDerivAt (fun w => (env "a" * env "e" ^ n * (env "m" + 1))⁻¹ * Φ "I1" w)
        (((env "a" * (env "m" + 1))⁻¹) * ((env "e" * t) ^ m * t ^ n) *
          (env "a" + env "b" * t ^ n) ^ p *
          (env "b" * env "c" ^ 2 * env "n" * (env "p" + 1) +
            env "c" * (env "b" * env "c" - 2 * env "a" * env "d") * (env "m" + 1) -
            env "a" * (env "m" + 1) * env "d" ^ 2 * t ^ n)) t := by
      convert hI.const_mul (env "a" * env "e" ^ n * (env "m" + 1))⁻¹ using 1
      rw [← hscale]
      rw [mul_inv, mul_inv, mul_inv]
      ring
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "c" ^ 2)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul_const _).sub
      hI').congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ he0, Toolkit.zpow_add_one_of _ _ hu]
    generalize (env "e" * t) ^ m = E
    generalize (env "a" + env "b" * t ^ n) ^ p = U
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    rw [hm] at hd hmne ⊢
    rw [hn, hp]
    push_cast at hd ⊢
    field_simp [ha, he, hmne]
    linear_combination
      (env "c" ^ 2 * E * U * env "b" * (p + 1)) * hkey

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    ReductionHolds I "x" rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition I _ (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator])

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_real_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.Holds .real :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.real _ (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.Holds .complex :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.complex _ (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.Holds .real :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The residual polynomial and the differentiated boundary term recombine. -/
theorem rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReduction_coefficient_identity {K : Type} [CommRing K]
    (a b c d m n p x : K) :
    (a + b * x) * ((b * c - a * d) ^ 2 * (m + 1) +
      b ^ 2 * c ^ 2 * n * (p + 1) + a * b * d ^ 2 * n * (p + 1) * x) -
      (b * c - a * d) ^ 2 * ((m + 1) * (a + b * x) + b * n * (p + 1) * x) =
      a * b ^ 2 * n * (p + 1) * (c + d * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- A derived rule with the same expressions and only the necessary denominator condition. -/
def rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder : CalculusRule :=
  { rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate with
    id := "integration.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder"
    conditions := [rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #28" }

/-- Every assignment satisfying the original variant also satisfies the generalized conditions. -/
theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_conditions_imply_conditions_without_order (I : FieldInterpretation K) (env : String → K)
    (h : ∀ c ∈ rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions, c.Holds I env) :
    ∀ c ∈ rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions, c.Holds I env := by
  intro c hc
  have hmem : c = rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator := by
    simpa [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder] using hc
  subst c
  exact h rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator])

/-- The proof needs only the denominator condition; no ordering assumption is used. -/
theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition (I : FieldInterpretation K) (cs : List Condition)
    (hmem : rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator ∈ cs) :
    ReductionHolds I "x" cs rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "a" * (env "b" ^ 2) * env "e" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator hmem
    simpa [rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator, Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have he : env "e" ≠ 0 := by
    intro h
    apply hd
    rw [h]
    ring
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkm, Toolkit.toInt_two] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkn, Toolkit.toInt_two] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hd2 : env "a" * env "b" ^ 2 * env "n" * (env "p" + 1) ≠ 0 := by
    intro h
    apply hd
    linear_combination env "e" * h
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body →
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkm, hkn, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [Defined, eval, hkm, hkn, hkp1, he, Toolkit.toInt_two]
    exact ⟨⟨hm0, hn0, fun h => hp0 (by omega)⟩, hn0⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he, hd2]
    exact ⟨fun h => hm0 (by omega), hn0, fun h => hp0 (by omega)⟩
  · simp only [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result =
      -(env "b" * env "c" - env "a" * env "d") ^ 2 * (env "e" * w) ^ (m + 1) *
        (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "b" ^ 2 * env "e" * env "n" * (env "p" + 1))⁻¹ +
        (env "a" * env "b" ^ 2 * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      intro w
      simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, sub_eq_add_neg]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body =
      (env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "c" + env "d" * t ^ n) ^ 2 := by
      simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, hkm, hkn, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
      rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result) = fun w =>
      -(env "b" * env "c" - env "a" * env "d") ^ 2 * (env "e" * w) ^ (m + 1) *
        (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "b" ^ 2 * env "e" * env "n" * (env "p" + 1))⁻¹ +
        (env "a" * env "b" ^ 2 * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w from funext hE]
    have hI : HasDerivAt (Φ "I1")
      ((env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ (p + 1) *
        ((env "b" * env "c" - env "a" * env "d") ^ 2 * (env "m" + 1) +
          env "b" ^ 2 * env "c" ^ 2 * env "n" * (env "p" + 1) +
          env "a" * env "b" * env "d" ^ 2 * env "n" * (env "p" + 1) * t ^ n)) t := by
      simpa [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, hkm, hkn, hkp1, Toolkit.toInt_two, sub_eq_add_neg] using hΦ
    have he0 : env "e" * t ≠ 0 ∨ 0 ≤ m := by
      by_cases h : m < 0
      · exact Or.inl (mul_ne_zero he (ht.1 h))
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + 1 := he0.imp_right (by omega)
    have hu1 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := hu.imp_right (by omega)
    have hkey : (n : K) * t ^ (n - 1) * t = (n : K) * t ^ n := by
      rcases em (n = 0) with hn0 | hn0
      · subst hn0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases hn' : n < 0
          · exact Or.inl (ht.2.1 hn')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (-(env "b" * env "c" - env "a" * env "d") ^ 2)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul_const _).add
      (hI.const_mul (env "a" * env "b" ^ 2 * env "n" * (env "p" + 1))⁻¹)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ he0, Toolkit.zpow_add_one_of _ _ hu]
    generalize (env "e" * t) ^ m = E
    generalize (env "a" + env "b" * t ^ n) ^ p = U
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    rw [hn, hp] at hd hd2 ⊢
    rw [hm]
    push_cast at hd hd2 ⊢
    have hi : (env "a" * env "b" ^ 2 * env "e" * (n : K) * ((p : K) + 1))⁻¹ =
        (env "a" * env "b" ^ 2 * (n : K) * ((p : K) + 1))⁻¹ * (env "e")⁻¹ := by
      rw [← mul_inv]
      congr 1
      ring
    rw [hi]
    have ha : env "a" ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hd2))
    have hb : env "b" ≠ 0 := by
      have h := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hd2))
      exact fun hb => h (by rw [hb]; simp)
    have hn0 : (n : K) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hd2)
    have hp0 : (p : K) + 1 ≠ 0 := right_ne_zero_of_mul hd2
    field_simp [ha, hb, hn0, hp0, he]
    linear_combination
      (-(env "b" * env "c" - env "a" * env "d") ^ 2 * E * U * env "b" * (p + 1)) * hkey

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    ReductionHolds I "x" rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition I _ (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator])

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_real_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.Holds .real :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.real _ (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.Holds .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.complex _ (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.Holds .real :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.conditions rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.body rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.integrals
      rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule_pointwise C _ (rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.integrals.head!.2) (rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have hc2 := hcs (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hom1 : I.toInt? ((-1 : 𝕜) + (km : 𝕜)) = some (-1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : I.toInt? ((km : 𝕜) + (-1 : 𝕜)) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : I.toInt? ((1 : 𝕜) + (km : 𝕜)) = some (1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : I.toInt? ((km : 𝕜) + (1 : 𝕜)) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : I.toInt? ((-2 : 𝕜) + (km : 𝕜)) = some (-2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : I.toInt? ((km : 𝕜) + (-2 : 𝕜)) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : I.toInt? ((2 : 𝕜) + (km : 𝕜)) = some (2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : I.toInt? ((km : 𝕜) + (2 : 𝕜)) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : I.toInt? ((km : 𝕜) - 1) = some (km - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : I.toInt? ((km : 𝕜) - 2) = some (km - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : I.toInt? (env "m" + 1) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : I.toInt? (env "m" + 2) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : I.toInt? (env "m" + -1) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : I.toInt? (env "m" + -2) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hon1 : I.toInt? ((-1 : 𝕜) + (kn : 𝕜)) = some (-1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : I.toInt? ((kn : 𝕜) + (-1 : 𝕜)) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : I.toInt? ((1 : 𝕜) + (kn : 𝕜)) = some (1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : I.toInt? ((kn : 𝕜) + (1 : 𝕜)) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : I.toInt? ((-2 : 𝕜) + (kn : 𝕜)) = some (-2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : I.toInt? ((kn : 𝕜) + (-2 : 𝕜)) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : I.toInt? ((2 : 𝕜) + (kn : 𝕜)) = some (2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : I.toInt? ((kn : 𝕜) + (2 : 𝕜)) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : I.toInt? ((kn : 𝕜) - 1) = some (kn - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : I.toInt? ((kn : 𝕜) - 2) = some (kn - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hop1 : I.toInt? ((-1 : 𝕜) + (kp : 𝕜)) = some (-1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : I.toInt? ((kp : 𝕜) + (-1 : 𝕜)) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : I.toInt? ((1 : 𝕜) + (kp : 𝕜)) = some (1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : I.toInt? ((kp : 𝕜) + (1 : 𝕜)) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : I.toInt? ((-2 : 𝕜) + (kp : 𝕜)) = some (-2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : I.toInt? ((kp : 𝕜) + (-2 : 𝕜)) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : I.toInt? ((2 : 𝕜) + (kp : 𝕜)) = some (2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : I.toInt? ((kp : 𝕜) + (2 : 𝕜)) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : I.toInt? ((kp : 𝕜) - 1) = some (kp - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : I.toInt? ((kp : 𝕜) - 2) = some (kp - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkq] at h0
  have heq : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hoq1 : I.toInt? ((-1 : 𝕜) + (kq : 𝕜)) = some (-1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq1 : I.toInt? ((kq : 𝕜) + (-1 : 𝕜)) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq2 : I.toInt? ((1 : 𝕜) + (kq : 𝕜)) = some (1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq2 : I.toInt? ((kq : 𝕜) + (1 : 𝕜)) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq3 : I.toInt? ((-2 : 𝕜) + (kq : 𝕜)) = some (-2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq3 : I.toInt? ((kq : 𝕜) + (-2 : 𝕜)) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq4 : I.toInt? ((2 : 𝕜) + (kq : 𝕜)) = some (2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq4 : I.toInt? ((kq : 𝕜) + (2 : 𝕜)) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq1 : I.toInt? ((kq : 𝕜) - 1) = some (kq - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq2 : I.toInt? ((kq : 𝕜) - 2) = some (kq - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkqp1 : I.toInt? (env "q" + 1) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqp2 : I.toInt? (env "q" + 2) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm1 : I.toInt? (env "q" + -1) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm2 : I.toInt? (env "q" + -2) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hzm : (km : 𝕜) = (kn : 𝕜) - 1 := by
    have h := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval, (I.toInt?_eq _ _).1 hkm, (I.toInt?_eq _ _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1 hc2
  have h0 := hF.self_of_nhds
  simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hem, hen, hep, heq, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2, hen]
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> simp_all
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, FieldInterpretation.toInt?_cast]
    assumption
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, hep, heq, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> simp_all
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, hep, heq, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, eval, derivativeExpr, hm1, hem, hen, hsn1, hqn1, hep, heq, FieldInterpretation.toInt?_cast]
    try field_simp
    try ring

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.Holds .real := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.Holds .complex := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.4 #14 when a e (m + 1) ≠ 0 -/
def rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 7090
  description := "RUBI 1.1.3.4 #14 when a e (m + 1) ≠ 0"
  provenance := Section01_01_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.4 #14** with `a e (m + 1) ≠ 0`. -/
theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hae : env "a" * env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hbc : env "b" * env "c" + -1 * env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" * (env "m" + 1) +
      -1 * env "b" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  rw [hm, hn, hp] at heq
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← hm]; exact right_ne_zero_of_mul hae
  have hj : j ≠ 0 := by
    intro h
    apply hbc
    rw [h] at heq
    push_cast at heq
    have : (env "a" * env "d" + -1 * env "b" * env "c") * ((k : 𝕜) + 1) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.1 this with h0 | h0
    · linear_combination (-1 : 𝕜) * h0
    · exact absurd h0 hm1
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body →
      (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧
        (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) → (j < 0 → w ≠ 0) →
      (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result := by
    intro w h1 h2 h3
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hae]
    exact ⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result =
        env "c" * (env "e" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "e" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body =
        (env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result) =
        fun w => env "c" * (env "e" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "e" * (env "m" + 1))⁻¹ from funext hE]
    have hct : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hct0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "c")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct0, Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "e" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    rw [hm] at hae ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hae]
    linear_combination (-(C * V * env "e" * T * t)) * heq

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.4 #24** with `b e (m + n (p + 1) + 1) ≠ 0` and `b (m + n (p + 1) + 1) ≠ 0`. -/
theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.body rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "b" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b" * (env "m" + env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.body →
      (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, hkm, hkn, hkp]
    exact ⟨h1', h2', h3'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    exact ⟨⟨⟨fun h => h1' (by omega), h2', fun h => h3' (by omega)⟩,
      ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hW1), right_ne_zero_of_mul (left_ne_zero_of_mul hW1)⟩,
      right_ne_zero_of_mul hW1⟩, left_ne_zero_of_mul hW2, right_ne_zero_of_mul hW2⟩
  · simp only [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkm, hkn, hkp]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.body =
        (env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, eval, hkm, hkn, hkp]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.result) =
        fun w => env "d" * (env "e" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "b" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1))⁻¹ +
          -1 * (env "a" * env "d" * (env "m" + 1) + -1 * env "b" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1)) * (env "b" * (env "m" + env "n" * (env "p" + 1) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hct : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hct0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.2.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "d")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct0, Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "e" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ j) ^ q = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    simp only [hm, hn, hp] at hW1 hW2 ⊢
    set u1 := (env "b" * env "e" * ((k : 𝕜) + (j : 𝕜) * ((q : 𝕜) + 1) + 1))⁻¹ with hu1_def
    set u2 := (env "b" * ((k : 𝕜) + (j : 𝕜) * ((q : 𝕜) + 1) + 1))⁻¹ with hu2_def
    have hU1 : env "b" * env "e" * ((k : 𝕜) + (j : 𝕜) * ((q : 𝕜) + 1) + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "b" * ((k : 𝕜) + (j : 𝕜) * ((q : 𝕜) + 1) + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hrel : env "e" * u1 = u2 := by
      have h0 : env "b" * ((k : 𝕜) + (j : 𝕜) * ((q : 𝕜) + 1) + 1) * (env "e" * u1 - u2) = 0 := by linear_combination hU1 - hU2
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hW2
      · linear_combination h
    push_cast
    linear_combination (C * Y * (env "c" + env "d" * T)) * hU2 +
      (u2 * C * Y * env "d" * ((q : 𝕜) + 1) * env "b") * key +
      (env "d" * C * Y * (((k : 𝕜) + 1) * (env "a" + env "b" * T) + t * ((q : 𝕜) + 1) * env "b" * (j : 𝕜) * R)) * hrel

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.Holds .real :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.4 #17** with `a b e (m + 1) ≠ 0` and `b ≠ 0`. -/
theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "a" * env "b" * env "e" * (env "m" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h2 : env "m" + env "n" * (env "p" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body →
      (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, hkm, hkn, hkp1]
    exact ⟨h1', h2', fun h => h3' (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    exact ⟨⟨⟨fun h => h1' (by omega), h2', fun h => h3' (by omega)⟩,
      ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hW1)),
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hW1))⟩,
        right_ne_zero_of_mul (left_ne_zero_of_mul hW1)⟩, right_ne_zero_of_mul hW1⟩, hb⟩
  · simp only [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkm, hkn, hkp1]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body =
        (env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, hkm, hkn, hkp]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result) =
        fun w => (env "b" * env "c" + -1 * env "a" * env "d") * (env "e" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a" * env "b" * env "e" * (env "m" + 1))⁻¹ +
          env "d" * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hct : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hct0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.2.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "b" * env "c" + -1 * env "a" * env "d")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct0, Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "e" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ j) ^ q = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    simp only [hm, hn, hp] at hW1 h2 ⊢
    set u1 := (env "a" * env "b" * env "e" * ((k : 𝕜) + 1))⁻¹ with hu1_def
    set u2 := (env "b")⁻¹ with hu2_def
    have hU1 : env "a" * env "b" * env "e" * ((k : 𝕜) + 1) * u1 = 1 := by
      rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "b" * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hb
    have hrel : env "a" * env "e" * ((k : 𝕜) + 1) * u1 = u2 := by
      have h0 : env "b" * (env "a" * env "e" * ((k : 𝕜) + 1) * u1 - u2) = 0 := by
        linear_combination hU1 - hU2
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hb
      · linear_combination h
    push_cast
    linear_combination (C * Y * (env "c" + env "d" * T)) * hU2 +
      ((env "b" * env "c" + -1 * env "a" * env "d") * u1 * env "e" * C * Y * ((q : 𝕜) + 1) * env "b") * key +
      ((env "b" * env "c" + -1 * env "a" * env "d") * u1 * env "e" * C * Y * env "b" * T) * h2 + ((env "b" * env "c" + -1 * env "a" * env "d") * C * Y) * hrel

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .real :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.4 #25** with `a2 b1 + a1 b2 = 0` and `b1 b2 e (m + n (p + 1) + 1) ≠ 0`:
`(a1 + b1 x^(n/2))(a2 + b2 x^(n/2)) = a1 a2 + b1 b2 xⁿ`. -/
theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hn2 : env "non2" = env "n" * 2⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_neg_one] using h
  have hab : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW1 : (env "b1" * env "b2" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b1" * env "b2" * (env "m" + env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm] at h
  rcases hkh : I.toInt? (env "non2") with _ | h
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh, hkp] at h
  rcases hkn : I.toInt? (env "n") with _ | nn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh, hkp, hkn] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_h : env "non2" = (h : 𝕜) := (I.toInt?_eq _ _).1 hkh
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have h_n : env "n" = 2 * (h : 𝕜) := by
    rw [← h_h, hn2]; field_simp
  have hnn : nn = 2 * h := by
    have h1 : I.toInt? (env "n") = some (2 * h) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
    rw [hkn] at h1
    exact Option.some.inj h1
  subst hnn
  have eh : I.toInt? (env "n" * 2⁻¹) = some h := by rw [← hn2]; exact hkh
  have e1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have h2ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body →
      ((k < 0 → ¬env "e" = 0 ∧ ¬w = 0) ∧ (h < 0 → ¬w = 0) ∧ (q < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0)) ∧
        (q < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0) := by
    intro w hd
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh, hkp, hkn] at hd
    exact ⟨hd.1.1, hd.1.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := hBody w hw
    simp [Defined, eval, hkm, hkp, eh, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨h0, h1, h2⟩, h1, h3⟩ | exact ⟨⟨h0, ⟨h1, h2⟩⟩, h1, h3⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := hBody w hw
    have g0 : k + 1 < 0 → ¬env "e" = 0 ∧ ¬w = 0 := fun hh => h0 (by omega)
    have g2 : q + 1 < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0 := fun hh => h2 (by omega)
    have g3 : q + 1 < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0 := fun hh => h3 (by omega)
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkp, eh, e1, em1, Toolkit.toInt_neg_one, h2ne]
    exact ⟨⟨⟨⟨g0, h1, g2⟩, h1, g3⟩, hW1'⟩, hW2'⟩
  · simp only [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hE, hT, hA⟩, hB⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ h := by
      by_cases hh : h < 0
      · exact Or.inl (hT hh)
      · exact Or.inr (by omega)
    have hE0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases hh : k < 0
      · exact Or.inl (mul_ne_zero (hE hh).1 (hE hh).2)
      · exact Or.inr (by omega)
    have hE1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hA0 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hA hh)
      · exact Or.inr (by omega)
    have hB0 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hB hh)
      · exact Or.inr (by omega)
    have hA1 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hA0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hB1 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hB0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * (env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkm, hkp, eh, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body = (env "e" * t) ^ k * (env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q * (env "c" + env "d" * (t ^ h) ^ 2) := by
      simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, hkm, hkh, hkp, hkn]
      rw [show (2 * h) = h * 2 by ring, zpow_mul]
      norm_cast
      try simp
    set W1 := (env "b1" * env "b2" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1))⁻¹ with hW1_def
    set W2 := (env "b1" * env "b2" * (env "m" + env "n" * (env "p" + 1) + 1))⁻¹ with hW2_def
    have hU1 : (env "b1" * env "b2" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1)) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b1" * env "b2" * (env "m" + env "n" * (env "p" + 1) + 1)) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) =
        fun w => env "d" * (env "e" * w) ^ (k + 1) * (env "a1" + env "b1" * w ^ h) ^ (q + 1) * (env "a2" + env "b2" * w ^ h) ^ (q + 1) * W1 + (-1 * (env "a1" * env "a2" * env "d" * (env "m" + 1) + -1 * env "b1" * env "b2" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1))) * W2 * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hkm, hkp, eh, e1, em1, Toolkit.toInt_neg_one, hW1_def, hW2_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow h t hx
    have hU1d : HasDerivAt (fun w => (env "a1" + env "b1" * w ^ h)) (env "b1" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU2d : HasDerivAt (fun w => (env "a2" + env "b2" * w ^ h)) (env "b2" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU1p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hU1d
    have hU2p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB1) hU2d
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) ((hasDerivAt_id' t).const_mul (env "e"))
    refine (((((hEp.const_mul (env "d")).mul hU1p).mul hU2p).mul_const W1).add (hΦ'.const_mul ((-1 * (env "a1" * env "a2" * env "d" * (env "m" + 1) + -1 * env "b1" * env "b2" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1))) * W2))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (h : 𝕜) * t ^ (h - 1) * t = (h : 𝕜) * t ^ h := by
      rcases em (h = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ h - 1 := by
          by_cases hh : h < 0
          · exact Or.inl (hT hh)
          · exact Or.inr (by omega)
        rw [show t ^ h = t ^ (h - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0, Toolkit.zpow_add_one_of _ _ hE0]
    generalize (env "a1" + env "b1" * t ^ h) ^ q = U1q
    generalize (env "a2" + env "b2" * t ^ h) ^ q = U2q
    generalize (env "e" * t) ^ k = Em
    generalize t ^ (h - 1) = T1 at k1 ⊢
    generalize t ^ h = Y at k1 ⊢
    clear_value W1 W2
    simp only [h_n, h_p, h_m] at hU1 hU2 ⊢
    push_cast
    linear_combination (Em * U1q * U2q * W1 * env "d" * env "e" * ((q : 𝕜) + 1) * (2 * Y * env "b1" * env "b2" + env "a1" * env "b2" + env "a2" * env "b1")) * k1 +
      (Em * U1q * U2q * W1 * Y * env "d" * env "e" * ((h : 𝕜) * (q : 𝕜) + (h : 𝕜) + (k : 𝕜) + 1)) * hab +
      (Em * U1q * U2q * Y ^ 2 * env "d" + (Em * U1q * U2q * env "a1" * env "a2" * env "d" * ((k : 𝕜) + 1)) * W2) * hU1 + (Em * U1q * U2q * env "c" - (Em * U1q * U2q * env "a1" * env "a2" * env "d" * ((k : 𝕜) + 1)) * env "e" * W1) * hU2

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .real := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .complex := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.4 #13: rewriting as the same integral. -/
theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.conditions
      rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.body rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.result
      rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_real : rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_complex : rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With an integer exponent the power `x^n` moves out of the binomials. -/
theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hcs
  obtain ⟨⟨hX, hN, hB⟩, -, hD⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ :=
    fun x h => by simpa using A.mul_int x n (-1) h
  have hf : ∀ (u v x : 𝕜) (j : ℤ), P.powDefined x n → P.powDefined (u + v * P.pow x n) (j : 𝕜) →
      P.powDefined (v + u * P.pow x (-n)) (j : 𝕜) ∧ P.pow (u + v * P.pow x n) (j : 𝕜) =
        P.pow x n ^ j * P.pow (v + u * P.pow x (-n)) (j : 𝕜) := fun u v x j h h' => by
    have h0 := A.ne_zero _ _ h
    have e : u + v * P.pow x n = P.pow x n * (v + u * P.pow x (-n)) := by
      rw [(hn x h).2]
      field_simp
      ring
    have h1 := K.ne_zero _ _ h'
    rw [e] at h1
    exact ⟨K.int_defined _ j (right_ne_zero_of_mul h1), by
      rw [e, K.pow_int, K.pow_int, mul_zpow]⟩
  have he : ∀ x : 𝕜, P.powDefined x m → P.powDefined x n → P.powDefined x (m + n * (k + l)) ∧
      P.pow x (m + n * (k + l)) = P.pow x m * (P.pow x n ^ k * P.pow x n ^ l) := fun x h h' => by
    have := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K A 1 (k + l) 0 (m + n * (k + l)) h h' (by push_cast; ring)
    rw [zpow_add₀ (A.ne_zero _ _ h')] at this
    simpa using this
  refine ⟨⟨⟨(hX.and hN).mono fun x h => (he x h.1 h.2).1, hN.mono fun x h => (hn x h).1,
    (hN.and hB).mono fun x h => (hf a b x k h.1 h.2).1⟩, hN.mono fun x h => (hn x h).1,
    (hN.and hD).mono fun x h => (hf c d x l h.1 h.2).1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have h1 := hN.self_of_nhds
  rw [(he t hX.self_of_nhds h1).2, (hf a b t k h1 hB.self_of_nhds).2,
    (hf c d t l h1 hD.self_of_nhds).2]
  ring

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .real :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.real _ (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .complex :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.complex _ (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .real :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.real _ (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.complex _ (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower
  _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate
  _root_.OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate
  _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero
  _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator
  _root_.OSR.Rubi.rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator
  _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_03_04.real_scaled_pow_add (e x m n : ℝ) (he : FieldInterpretation.real.lt 0 e)
    (hx : PowerExtension.real.powDefined x n) (hm : PowerExtension.real.powDefined (e * x) m) :
    PowerExtension.real.powDefined e n ∧ PowerExtension.real.pow e n ≠ 0 ∧
      PowerExtension.real.powDefined (e * x) (m + n) ∧ PowerExtension.real.pow (e * x) (m + n) =
        PowerExtension.real.pow (e * x) m * (PowerExtension.real.pow e n * PowerExtension.real.pow x n) :=
  Toolkit.real_scaled_pow_add_eq_mul e x m n (Or.inl he) hx hm

theorem Section01_01_03_04.complex_scaled_pow_add (e x m n : ℂ) (he : FieldInterpretation.complex.lt 0 e)
    (hx : PowerExtension.complex.powDefined x n) (hm : PowerExtension.complex.powDefined (e * x) m) :
    PowerExtension.complex.powDefined e n ∧ PowerExtension.complex.pow e n ≠ 0 ∧
      PowerExtension.complex.powDefined (e * x) (m + n) ∧ PowerExtension.complex.pow (e * x) (m + n) =
        PowerExtension.complex.pow (e * x) m * (PowerExtension.complex.pow e n * PowerExtension.complex.pow x n) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ e = r := by
    simp only [FieldInterpretation.complex] at he
    exact ⟨e.re, he.2.2, Complex.ext rfl he.2.1⟩
  have he0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rcases hx with hx | ⟨hx0, k, hk⟩
  · have hx0 := Complex.slitPlane_ne_zero hx
    have hs : (r : ℂ) * x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hx ⊢
      simpa [hr, hr.ne'] using hx
    refine ⟨Or.inl (by simpa using hr), ?_, Or.inl hs, ?_⟩
    · exact fun h => he0 (Complex.cpow_eq_zero_iff _ _ |>.1 h).1
    · refine (Complex.cpow_add _ _ (mul_ne_zero he0 hx0)).trans (congrArg _ ?_)
      simp only [PowerExtension.complex]
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero he0 hx0), Complex.cpow_def_of_ne_zero he0,
        Complex.cpow_def_of_ne_zero hx0, Complex.log_ofReal_mul hr hx0, Complex.ofReal_log hr.le,
        ← Complex.exp_add]
      ring_nf
  · exact Toolkit.scaled_pow_add_eq_mul PowerDerivativeLaws.complex he0 hk (Or.inr ⟨hx0, k, hk⟩) hm

omit [CharZero 𝕜] in
/-- #14: one antiderivative factor, when the remaining integral vanishes. -/
theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul (c * (a * e * (m + 1))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (X * U * y) * hrel

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #17: raising the exponent of `a + b x^n`, when `m + n (p + 1) + 1 = 0`. -/
theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨⟨⟨ha, hb⟩, -⟩, hm⟩, -⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul
      ((b * c + -(a * d)) * (a * b * e * (m + 1))⁻¹)).add
    (h1.const_mul (d * b⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (-X * U * b * y * (b * c + -(a * d))) * hrel

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #28: raising the exponent of `a + b x^n`. -/
theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions
      rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.body
      rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.result
        rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨ha, hb2⟩, -⟩, hn⟩, hp⟩ := hcs
  have hb : b ≠ 0 := fun h => hb2 (by simp [h])
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul
    (-((b * c + -(a * d)) ^ 2 * (a * b ^ 2 * e * n * (p + 1))⁻¹))).add
    (h1.const_mul ((a * b ^ 2 * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_real : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_complex : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsForAllExponents
  .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #16: raising the exponent of `e x`, when `m + n (p + 1) + 1 = 0`. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (scale : ∀ e x m n : 𝕜, I.lt 0 e → P.powDefined x n → P.powDefined (e * x) m →
      P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
        P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, hor, -, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hs (x : 𝕜) (h₁ : P.powDefined x n) (h₂ : P.powDefined (e * x) m) :=
    hor.elim (fun ⟨k, hk⟩ => Toolkit.scaled_pow_add_eq_mul K he0 ((I.toInt?_eq _ _).1 hk) h₁ h₂)
      fun h => scale e x m n h h₁ h₂
  have hXn := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.1
  obtain ⟨hen, hen0, -, hXn1⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul
      (c * (a * e * (m + 1))⁻¹)).add
    (h1.const_mul (d * (P.pow e n)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [hXn1, K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow e n = en at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (-X * U * b * c * y) * hrel

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_03_04.real_scaled_pow_add

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_03_04.complex_scaled_pow_add

/-- #15: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`, when the remaining integral
vanishes. -/
theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha1, ha2⟩, -⟩, hm⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hX, hN, hD⟩, -, hF⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, ?_⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (c * (a1 * a2 * e * (m + 1))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one m hX0, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  field_simp
  rw [← hzD, ← hzF]
  linear_combination (X * U * V * y ^ 2) * h2 - (X * U * V * c * y * (m + 1 + (p + 1) * N)) * h1

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

/-- #25: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`. -/
theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions
      rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body
      rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, -, ⟨⟨⟨hb1, hb2⟩, -⟩, hs⟩, -⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hX, hN, hD⟩, -, hF⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (d * (b1 * b2 * e * (m + 2 * N * (p + 1) + 1))⁻¹)).add (hΦ.const_mul
    ((b1 * b2 * c * (m + 2 * N * (p + 1) + 1) + -(a1 * a2 * d * (m + 1))) *
      (b1 * b2 * (m + 2 * N * (p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one m hX0, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  generalize hs' : m + 2 * N * (p + 1) + 1 = s at hs ⊢
  field_simp
  rw [← hzD, ← hzF, ← hs']
  linear_combination (-X * U * V * d * y * (m + 1 + (p + 1) * N)) * h1

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- #9: the substitution `u = x^n` for `m = n - 1`. -/
theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.conditions
      rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.body
      rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.integrals
        rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hm, hn0⟩ := hcs
  obtain rfl : m = n + -1 := by linear_combination hm
  obtain ⟨⟨-, hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨⟨hN, K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert (hΦ.comp t (K.hasDerivAt_pow_div hN.self_of_nhds)).const_mul n⁻¹ using 1
  · rfl
  rw [K.pow_add_neg_one n ht]
  field_simp

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_complex : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- Release #19: `c + d x^n = (c - a d / b) + (d / b) (a + b x^n)`. -/
theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.conditions
      rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.body
      rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.result
      rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_add_one p hA0]
  field_simp
  ring

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_real : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_complex : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision.HoldsForAllExponents
  .complex :=
  rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #16 without order conditions: at `a = 1`, `e = -1`, `n = 1/2`, `p = -3`, `b = c = d = m = 0`
and `x = 1` the integrand is defined, but the integral contains `(-x)^(1/2)`. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_not_holds_real :
    ¬rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else if s = "p" then -3 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real,
      FieldInterpretation.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨h0.mono fun x h => Or.inr ⟨h.ne', 0, by simp⟩, h0.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_not_holds_complex :
    ¬rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else if s = "p" then -3 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    exact ⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩, h0.mono fun x h =>
      Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
    FieldInterpretation.complex, Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff]) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

/-- #27 without order conditions: at `a = 1`, `e = -1`, `n = 1/2`, all other constants `0` and `x
= 1` the integrand is defined, but the integral contains `(-x)^(1/2)`. -/
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_not_holds_real :
    ¬rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real,
      FieldInterpretation.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨h0.mono fun x h => Or.inr ⟨h.ne', 0, by simp⟩, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_not_holds_complex :
    ¬rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    exact ⟨⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩, h0.mono fun x h =>
      Or.inl h⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
    FieldInterpretation.complex, Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff]) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    1) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution .real :=
  rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution .complex :=
  rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.conditions rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.body rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.result rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hz1 : e ^ (k1 + 1) = e ^ k1
      * e := zpow_eq_of_exponent_shift (n := k1) H3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hb1 : (e * x) ^ (k1 + 1) = e ^ k1 * e * (x ^ k1 * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + 1) (r := P.pow (e * x) m * (e ^ k1 * e
      * (x ^ k1 * x))) 1 (k1 + 1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + 1) (r := e ^ k1 * e) (k1 + 1) (H3)
      (by push_cast; ring) (hz1)
  have hb2 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp4 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨⟨H10, hp1.1, H12⟩, hp1.1⟩, ⟨⟨⟨hp2.1, hp1.1, hp6.1⟩, hp3.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H3)) (H3))) (H2)⟩,
      mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + (k1 : 𝕜) * (p + 2) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real : rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex : rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .complex := rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.conditions rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.body rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.result rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, Ho2, Ho3, Ho4, Ho5, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (e) (x) _ Ho1 H2 H11
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H11
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n
      * P.pow x n)) 1 1 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : m + 1 ≠ 0 := fun h0 => Ho3.elim (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; ring))) (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; linear_combination (1) * h0)))
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H2)) (hn1)
  have hn3 : a * P.pow e n * (m + 1) ≠ 0 := by
    rw [show a * P.pow e n * (m + 1) = P.pow e n * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.pow_ne hsc1.1)) (H4)) (hn1)
  refine ⟨⟨hp4.1, H11, H12⟩, ⟨⟨⟨hp1.1, H11, hp5.1⟩, hn2⟩, hsc1.1, hn3⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_real : rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_complex : rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex :=
    rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.body rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.result rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a1" = a1, env "b1" = b1, env "non2" = non2,
      env "p" = p, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, Ho1, Ho2, Ho3, Ho4, Ho5, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H12, H13, H14⟩, H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (e) (x) _ Ho1 H1 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n * P.pow x (n
      * 2⁻¹) ^ 2)) 1 1 0 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2, hp1.2]; simp only [zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := fun h0 => Ho3.elim (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; ring))) (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; linear_combination (1) * h0)))
  have hn2 : -(a2 * b1) / b2 * a2 * e * (m + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * e * (m + 1) = ((-1) * b1 * e * (m + 1)
        * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1))
        (hn1)) (pow_ne_zero _ H7)) (H8)
  have hn3 : -(a2 * b1) / b2 * a2 * P.pow e n * (m + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * P.pow e n * (m + 1) = ((-1) * P.pow e n * b1 * (m + 1)
        * a2 ^ 2) / (b2) by (generalize P.pow e n = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        ((L.pow_ne hsc1.1))) (H4)) (hn1)) (pow_ne_zero _ H7)) (H8)
  refine ⟨⟨⟨hp5.1, H13, H14⟩, H13, H16⟩, ⟨⟨⟨⟨hp2.1, H13, hp6.1⟩, H13, hp7.1⟩, hn2⟩, hsc1.1, hn3⟩,
      ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X4 at *
  generalize P.pow (a2 + b2 * X1) p = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex :=
    rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy_holds_complex_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy, rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy_holds_complex : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy, rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy_holds_real : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy, rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy_holds_real_integer_exponents : rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy, rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule019XPowerTimesBinomialPowerTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_complex : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_real : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_complex : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_real : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_complex_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_complex : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_real : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_real_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_complex_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_complex : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_real : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_real_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_complex : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_real : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents
