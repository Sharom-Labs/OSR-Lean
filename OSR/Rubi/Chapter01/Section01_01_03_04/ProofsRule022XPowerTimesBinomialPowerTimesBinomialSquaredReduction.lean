module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules024To028OfXPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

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

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_off_all_cuts : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_off_all_cuts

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
open OSR OSR.Calculus OSR.Toolkit

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .real :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.real _ (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .complex :=
  rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.complex _ (by simp [rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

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
theorem rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_not_holds_off_all_cuts :
    ¬rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder.HoldsOffAllCuts .complex := by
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

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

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

theorem OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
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
    rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real : rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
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
    rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real.off_all_cuts_real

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
