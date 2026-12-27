module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.ProportionalFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0)]
  priority := 12107
  description := "RUBI 1.1.3.4 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#29"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨k, hk⟩, -, hM, hEd, ⟨hb, hEne⟩, -⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  have hmn : ∀ v, P.powDefined (e * v) m → P.powDefined (e * v) (m + n + 1) := fun v hv =>
    K.defined_of_eq_add_int (k + 1) hv (by rw [hn]; push_cast; ring)
  refine ⟨⟨⟨hE, hX, hA⟩, hX⟩, fun Φ h1 => ⟨⟨⟨⟨hE.mono hmn, hX, hA.mono fun v hv => K.defined_add_one hv⟩,
    hEd, Or.inl ⟨⟨hb, hEne⟩, hM⟩⟩, Or.inl ⟨hb, hM⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have he : e ≠ 0 := left_ne_zero_of_mul hEt
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hb hEne) hM)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hb hM)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (hmn t hE0) ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial_pow_sub_one hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert (((hP1.const_mul (P.pow d 2)).mul hB).mul_const
      (P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1))).add
    (h1.const_mul (P.pow (b * (m + n * (p + 2) + 1)) (-1))) using 1
  generalize P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (b * (m + n * (p + 2) + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_eq_pow_mul_zpow k hEt (show m + n = m + (k : 𝕜) by rw [hn]),
    K.pow_eq_pow_mul_zpow (k + 1) hEt (show m + n + 1 = m + ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring),
    K.pow_add_one p hAn]
  rw [show n + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring, K.pow_int] at hi1
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  have hPX : P.pow t n = t ^ k := by rw [hn, K.pow_int]
  rw [hPX] at hY ⊢
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two, mul_zpow, zpow_add_one₀ he, zpow_add_one₀ hT] at hi1 ⊢
  generalize e ^ k = ek, t ^ k = X at *
  linear_combination (-(E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * D2)) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) +
      E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * ek * e * D1) * hi2 +
    (-(d ^ 2 * E * Z * ek * e * X * D1 * (p + 1) * b * n)) * hY

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_real : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Denominator condition for the order-free variant. -/
def rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator : Condition :=
  .ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e")
    (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m")
    (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0)

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI 1.1.3.4 #29 without its order conditions, for integer `n`. -/
def rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder : CalculusRule :=
  { rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate with
    id := "integration.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder"
    conditions := [.int (.var "n"), .ne (.var "e") (.int 0), rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #29 for an integer exponent n" }

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.conditions rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.body
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.result rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, -, hEd, ⟨hb, hEne⟩, hM⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  have hmn : ∀ v, P.powDefined (e * v) m → P.powDefined (e * v) (m + n + 1) := fun v hv =>
    K.defined_of_eq_add_int (k + 1) hv (by rw [hn]; push_cast; ring)
  refine ⟨⟨⟨hE, hX, hA⟩, hX⟩, fun Φ h1 => ⟨⟨⟨⟨hE.mono hmn, hX, hA.mono fun v hv => K.defined_add_one hv⟩,
    hEd, Or.inl ⟨⟨hb, hEne⟩, hM⟩⟩, Or.inl ⟨hb, hM⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have he : e ≠ 0 := left_ne_zero_of_mul hEt
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hb hEne) hM)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hb hM)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (hmn t hE0) ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial_pow_sub_one hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert (((hP1.const_mul (P.pow d 2)).mul hB).mul_const
      (P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1))).add
    (h1.const_mul (P.pow (b * (m + n * (p + 2) + 1)) (-1))) using 1
  generalize P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (b * (m + n * (p + 2) + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_eq_pow_mul_zpow k hEt (show m + n = m + (k : 𝕜) by rw [hn]),
    K.pow_eq_pow_mul_zpow (k + 1) hEt (show m + n + 1 = m + ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring),
    K.pow_add_one p hAn]
  rw [show n + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring, K.pow_int] at hi1
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  have hPX : P.pow t n = t ^ k := by rw [hn, K.pow_int]
  rw [hPX] at hY ⊢
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two, mul_zpow, zpow_add_one₀ he, zpow_add_one₀ hT] at hi1 ⊢
  generalize e ^ k = ek, t ^ k = X at *
  linear_combination (-(E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * D2)) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) +
      E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * ek * e * D1) * hi2 +
    (-(d ^ 2 * E * Z * ek * e * X * D1 * (p + 1) * b * n)) * hY

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .real :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .complex :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

/-- The residual polynomial and differentiated boundary term recombine. -/
theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction_coefficient_identity {K : Type} [CommRing K]
    (a b c d m n p x : K) :
    d ^ 2 * x * ((m + n + 1) * (a + b * x) + b * n * (p + 1) * x) +
      (b * c ^ 2 * (m + n * (p + 2) + 1) +
        d * ((2 * b * c - a * d) * (m + n + 1) + 2 * b * c * n * (p + 1)) * x) =
      b * (m + n * (p + 2) + 1) * (c + d * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- This derived rule replaces the order condition by non-vanishing of e. -/
def rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder : CalculusRule :=
  { rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate with
    id := "integration.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder"
    conditions := [.ne (.var "e") (.int 0), rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #29" }

/-- RUBI 1.1.3.4 #29 with nonzero denominator. -/
theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions (I : FieldInterpretation K) (cs : List Condition)
    (he_mem : .ne (.var "e") (.int 0) ∈ cs)
    (hd_mem : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator ∈ cs) :
    ReductionHolds I "x" cs rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals := by
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) he_mem
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkm, Toolkit.toInt_two] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkn, Toolkit.toInt_two] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkmn1 : I.toInt? (env "m" + env "n" + 1) = some (m + n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hd : env "b" * env "e" ^ (n + 1) *
      (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
    have h := hc rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator hd_mem
    have h' : (n + 1 < 0 → env "e" ≠ 0) ∧
        env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
      simpa [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator, Condition.Holds, Defined, eval, hkn1] using h
    exact h'.2
  have hd2 : env "b" * (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
    intro h
    apply hd
    linear_combination env "e" ^ (n + 1) * h
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body →
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, hkm, hkn, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [Defined, eval, hkm, hkn, hkp, he, Toolkit.toInt_two]
    exact ⟨⟨hm0, hn0, hp0⟩, hn0⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkmn1, hkn1, hkn, hkp1,
      Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he, hd2]
    exact ⟨fun h => if hn : n < 0 then hn0 hn else hm0 (by omega),
      hn0, fun h => hp0 (by omega)⟩
  · simp only [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (assignmentWithIntegralValues env (rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result =
      env "d" ^ 2 * (env "e" * w) ^ (m + n + 1) *
        (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ +
        (env "b" * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ * Φ "I1" w := by
      intro w
      simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, assignmentWithIntegralValues, hkmn1, hkn1, hkn, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body =
      (env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "c" + env "d" * t ^ n) ^ 2 := by
      simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, hkm, hkn, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result) = fun w =>
      env "d" ^ 2 * (env "e" * w) ^ (m + n + 1) *
        (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ +
        (env "b" * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ * Φ "I1" w from funext hE]
    have hI : HasDerivAt (Φ "I1")
      ((env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "b" * env "c" ^ 2 * (env "m" + env "n" * (env "p" + 2) + 1) +
          env "d" * ((2 * env "b" * env "c" - env "a" * env "d") * (env "m" + env "n" + 1) +
            2 * env "b" * env "c" * env "n" * (env "p" + 1)) * t ^ n)) t := by
      simpa [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, eval, hkm, hkn, hkp, Toolkit.toInt_two, sub_eq_add_neg] using hΦ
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
    have heMN : env "e" * t ≠ 0 ∨ 0 ≤ m + n := by
      rcases he0 with he0 | hm0
      · exact Or.inl he0
      · rcases hx with hx | hn0
        · exact Or.inl (mul_ne_zero he hx)
        · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + n + 1 := heMN.imp_right (by omega)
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
    have hscale : (env "e" * t) ^ (m + n) = (env "e" * t) ^ m * env "e" ^ n * t ^ n := by
      by_cases ht0 : t = 0
      · have hm0 : 0 ≤ m := by by_contra h; exact ht.1 (by omega) ht0
        lift m to ℕ using hm0
        have hn0 : 0 ≤ n := by by_contra h; exact ht.2.1 (by omega) ht0
        lift n to ℕ using hn0
        rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add, mul_pow]
        simp only [zpow_natCast]
        ring
      · rw [zpow_add₀ (mul_ne_zero he ht0), mul_zpow]
        simp only [mul_zpow]
        ring
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + n + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "d" ^ 2)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul_const _).add
      (hI.const_mul (env "b" * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ heMN, Toolkit.zpow_add_one_of _ _ hu]
    rw [hscale]
    generalize (env "e" * t) ^ m = E
    generalize (env "a" + env "b" * t ^ n) ^ p = U
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    rw [hm, hn, hp] at hd hd2 ⊢
    push_cast at hd hd2 ⊢
    have hi : (env "b" * env "e" ^ (n + 1) * ((m : K) + (n : K) * ((p : K) + 2) + 1))⁻¹ =
        (env "b" * ((m : K) + (n : K) * ((p : K) + 2) + 1))⁻¹ *
          (env "e" ^ n)⁻¹ * (env "e")⁻¹ := by
      rw [Toolkit.zpow_add_one_of _ _ (Or.inl he)]
      rw [← mul_inv]
      rw [← mul_inv]
      congr 1
      ring
    rw [hi]
    have hb : env "b" ≠ 0 := left_ne_zero_of_mul hd2
    have hL : (m : K) + (n : K) * ((p : K) + 2) + 1 ≠ 0 := right_ne_zero_of_mul hd2
    have hen : env "e" ^ n ≠ 0 := zpow_ne_zero _ he
    field_simp [hb, hL, he, hen]
    linear_combination
      (env "d" ^ 2 * E * U * T * env "b" * (p + 1)) * hkey

/-- The original conditions imply the order-free conditions for interpretations
    that interpret positivity of integer constants faithfully. -/
theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_conditions_imply_conditions_without_order (I : FieldInterpretation K)
    (hlt : ∀ j : ℤ, I.lt 0 (j : K) → 0 < j) (env : String → K)
    (hc : ∀ c ∈ rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions, c.Holds I env) :
    ∀ c ∈ rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions, c.Holds I env := by
  have hi := hc (.int (.var "n")) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate])
  obtain ⟨n, hn⟩ : ∃ n : ℤ, I.toInt? (env "n") = some n := by
    simpa [Condition.Holds, Defined, eval] using hi
  have hn' : env "n" = (n : K) := (I.toInt?_eq _ _).1 hn
  have hpos := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate])
  have hnpos : 0 < n := hlt n (by simpa [Condition.Holds, Defined, eval, hn'] using hpos)
  have hd := hc rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator])
  have hkn1 : I.toInt? (env "n" + 1) = some (n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn']; push_cast; ring)
  have hd' : env "b" * env "e" ^ (n + 1) *
      (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
    have h : (n + 1 < 0 → env "e" ≠ 0) ∧
        env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
      simpa [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator, Condition.Holds, Defined, eval, hkn1] using hd
    exact h.2
  have he : env "e" ≠ 0 := by
    intro h
    apply hd'
    rw [h, zero_zpow (n + 1) (by omega)]
    ring
  intro c hmem
  simp only [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simpa [Condition.Holds, Defined, eval] using he
  · exact hd

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K)
    (hlt : ∀ j : ℤ, I.lt 0 (j : K) → 0 < j) :
    ReductionHolds I "x" rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.conditions rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.body
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.result rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.integrals := by
  intro env hc t hF
  exact rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions I _ (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder]) env
    (rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_conditions_imply_conditions_without_order I hlt env hc) t hF

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_real_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.Holds .real :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.real _ (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_complex_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.Holds .complex :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.complex _ (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder])

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.Holds .real :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real (by intro j h; change (0 : ℝ) < (j : ℝ) at h; exact_mod_cast h)

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.Holds .complex :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex (by intro j h; have h' := h.2.2; exact_mod_cast h')

end

section
open OSR OSR.Calculus OSR.Toolkit

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .real :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.real _ (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .complex :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.complex _ (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower
  _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne
  _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator
  _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #29 over `ℝ`: lowering the degree in `x^n`. -/
theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (scale : ∀ e x m n : 𝕜, P.powDefined e n → P.powDefined x n → P.powDefined (e * x) m →
      P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
        P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.body
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.result
        rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨hn1, hd⟩⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hen : P.powDefined e n := by simpa using K.defined_add_neg_one hn1
  obtain ⟨⟨hb, hen1⟩, hs0⟩ := hd
  have hs (x : 𝕜) (h₁ : P.powDefined x n) (h₂ : P.powDefined (e * x) m) := scale e x m n hen h₁ h₂
  have hXn := (hN.and hX).mono fun x hx => K.defined_add_one (hs x hx.1 hx.2).2.2.1
  obtain ⟨-, hen0, -, hXn1⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXn.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul
    (d ^ 2 * (b * P.pow e (n + 1) * (m + n * (p + 2) + 1))⁻¹)).add
    (h1.const_mul ((b * (m + n * (p + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one (m + n) hX0, hXn1, K.pow_add_one n he0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow e n = en at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hs' : m + n * (p + 2) + 1 = s at hs0 ⊢
  field_simp
  rw [← hzA, ← hs']
  ring

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_real : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsForAllExponents .real :=
  rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_scaled_pow_add_eq_mul

/-- #29 without order conditions over `ℂ`: at `a = b = 1`, `e = i`, `n = 1/2`, all other constants
`0` and `x = i` the integrand is defined, but the result contains `(-1)^(3/2)`. -/
theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_not_holds_complex :
    ¬rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "e" then
    Complex.I else if s = "n" then 1/2 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex]
    exact Or.inl (by simp [Complex.mem_slitPlane_iff])
  have hF : ∀ᶠ v in 𝓝 (Complex.I : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update env "x" v)
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 Complex.I, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff])
    have h1 : ∀ᶠ x in 𝓝 Complex.I, x ≠ 1 :=
      eventually_ne_nhds fun h => by simpa using congrArg Complex.re h
    refine ⟨⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩,
      h0.mono fun x h => Or.inl h, h1.mono fun x h => Or.inr ⟨fun h' => h ?_, 0, by simp⟩⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    rw [← Complex.cpow_ofNat_inv_pow x 2, eq_neg_of_add_eq_zero_right h']
    norm_num
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.integrals,
      HasDerivAt (Φ i.1) (evalWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update env "x" Complex.I) i.2) Complex.I := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" Complex.I)
      ((rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.integrals.map Prod.snd).headD (.int 0)) * v, fun i
        hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs Complex.I hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.complex,
    FieldInterpretation.complex,
    Function.update] at hG
  exact hG.1.1.1.2.elim (by norm_num [Complex.mem_slitPlane_iff])
    (Toolkit.not_intCast_of_not_dvd 3 2 (by norm_num) (by norm_num))

theorem rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_not_holds_with_principal_values :
    ¬rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsWithPrincipalValues .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "e" then
    Complex.I else if s = "n" then 1/2 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex]
    exact Or.inl (by simp [Complex.mem_slitPlane_iff])
  have hF : ∀ᶠ v in 𝓝 (Complex.I : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update env "x" v)
      rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 Complex.I, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff])
    have h1 : ∀ᶠ x in 𝓝 Complex.I, x ≠ 1 :=
      eventually_ne_nhds fun h => by simpa using congrArg Complex.re h
    refine ⟨⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩,
      h0.mono fun x h => Or.inl h, h1.mono fun x h => Or.inr ⟨fun h' => h ?_, 0, by simp⟩⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    rw [← Complex.cpow_ofNat_inv_pow x 2, eq_neg_of_add_eq_zero_right h']
    norm_num
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.integrals,
      HasDerivAt (Φ i.1) (evalWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update env "x" Complex.I) i.2) Complex.I := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" Complex.I)
      ((rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.integrals.map Prod.snd).headD (.int 0)) * v, fun i
        hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h.reduction_at rfl env (by constants_off_cuts [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, env]) hcs Complex.I hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.complex,
    FieldInterpretation.complex,
    Function.update] at hG
  exact hG.1.1.1.2.elim (by norm_num [Complex.mem_slitPlane_iff])
    (Toolkit.not_intCast_of_not_dvd 3 2 (by norm_num) (by norm_num))

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex

theorem OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real

theorem OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real_integer_exponents : rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate, rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReduction])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion.conditions rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion.body rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion.result rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn1 : I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (a + b * P.pow x n) 2 * h)
  refine ⟨⟨⟨⟨H7, H9⟩, ⟨H7, H11⟩, hn1⟩, ⟨⟨H7, H9⟩, H7, H11⟩, H12⟩, ⟨H4, H4⟩, ?_⟩
  have hn3 : I.root (a + b
      * P.pow x n) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (c + d * P.pow x n) 2 * h)
  have hs1 := L.root_sq _ H9
  generalize P.pow x n = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(X1 * b) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion_holds_real : rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion_holds_complex : rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_03_04Version4_16Rule051XPowerOverTwoSqrtsOfBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
