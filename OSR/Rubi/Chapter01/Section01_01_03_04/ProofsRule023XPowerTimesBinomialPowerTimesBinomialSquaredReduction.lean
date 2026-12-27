module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules024To028OfXPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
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

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_complex : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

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

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_off_all_cuts : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_off_all_cuts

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
open OSR OSR.Calculus OSR.Toolkit

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .real :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.real _ (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

theorem rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder.Holds .complex :=
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate_holds_of_mem_denominator_condition FieldInterpretation.complex _ (by simp [rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder])

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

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
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionAnyExponentOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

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

theorem OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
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
    rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real : rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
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
    rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionIntegerExponentsAnyOrder_holds_real.off_all_cuts_real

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
