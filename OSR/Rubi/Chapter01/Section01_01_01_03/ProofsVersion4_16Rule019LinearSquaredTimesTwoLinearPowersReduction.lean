module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2))))))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)]
  priority := 12104
  description := "RUBI 1.1.1.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#19"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hN⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  refine ⟨⟨hC, hE⟩, fun Φ h1 => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
    hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hN⟩⟩, ?_⟩⟩
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hN)
  have hL : HasDerivAt (fun v => b * (a + b * v)) (b * b) t := by
    simpa using (((hasDerivAt_id' t).const_mul b).const_add a).const_mul b
  convert ((((hL.mul (K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hC0))).mul
    (K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 3)) (-1))).add
    (h1.const_mul (P.pow (d * f * (n + p + 3)) (-1)))) using 1
  generalize P.pow (d * f * (n + p + 3)) (-1) = D at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  simp only [K.pow_two]
  generalize P.pow (c + d * t) n = X, P.pow (e + f * t) p = Y
  linear_combination (-(X * Y * (a + b * t) ^ 2)) * hi

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.conditions rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.body
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.linearABTimesLinearPowersKAndP (.var "n")) (Toolkit.linearABTimesLinearPowersKAndP (Toolkit.exponentPlusOne "n"))
    (Toolkit.linearRemainderAfterDivision "c" "d" "a" "b") (Toolkit.quotientOfVariables "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearABTimesLinearPowersKAndP, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hn, hp, Toolkit.toInt_add_one hn, Toolkit.toInt_neg_one, hd, two]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ n h0.1]
  linear_combination (env "a" + env "b"*t) * (env "c" + env "d"*t)^n *
    (env "e" + env "f"*t)^p * Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "c") _ (env "a") (env "b") t hd

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.Holds .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.Holds .complex :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- RUBI 1.1.1.3 #19 with the denominator required to be nonzero. -/
theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" * env "f" * (env "n" + env "p" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f"))
      (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))
      (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hkn, Toolkit.toInt_two] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body →
      (n < 0 → env "c" + env "d" * w ≠ 0) ∧
      (p < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hkn, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkn, hkp, Toolkit.toInt_two]
    exact h
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkn1, hkp1, Toolkit.toInt_neg_one, hd]
    exact ⟨fun h' => h.1 (by omega), fun h' => h.2 (by omega)⟩
  · simp only [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result =
      (env "b" * (env "a" + env "b" * w) * (env "c" + env "d" * w) ^ (n + 1) *
        (env "e" + env "f" * w) ^ (p + 1) + Φ "I1" w) *
        (env "d" * env "f" * (env "n" + env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, eval, assignmentWithIntegralValues, hkn1, hkp1, Toolkit.toInt_neg_one]
      ring
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body =
      (env "a" + env "b" * t) ^ 2 * (env "c" + env "d" * t) ^ n *
        (env "e" + env "f" * t) ^ p := by
      simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, eval, hkn, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result) = fun w =>
      (env "b" * (env "a" + env "b" * w) * (env "c" + env "d" * w) ^ (n + 1) *
        (env "e" + env "f" * w) ^ (p + 1) + Φ "I1" w) *
        (env "d" * env "f" * (env "n" + env "p" + 3))⁻¹ from funext hE]
    have hu : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hv : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hu1 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ n + 1 := hu.imp_right (by omega)
    have hv1 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ p + 1 := hv.imp_right (by omega)
    have hI : HasDerivAt (Φ "I1")
      ((env "c" + env "d" * t) ^ n * (env "e" + env "f" * t) ^ p *
        (env "a" ^ 2 * env "d" * env "f" * (env "n" + env "p" + 3) -
          env "b" * (env "b" * env "c" * env "e" + env "a" *
            (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1))) +
          env "b" * (env "a" * env "d" * env "f" * (env "n" + env "p" + 4) -
            env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) * t)) t := by
      simpa [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, eval, hkn, hkp, Toolkit.toInt_two, sub_eq_add_neg] using hΦ
    refine ((((((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).const_mul (env "b")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (n + 1) _ hu1)
        (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hv1)
        (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).add hI |>.mul_const _ |>.congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu, Toolkit.zpow_add_one_of _ _ hv]
    rw [hn, hp] at hd ⊢
    push_cast at hd ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination (env "c" + env "d" * t) ^ n * (env "e" + env "f" * t) ^ p *
      three_linear_powers_reduction_identity (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (n : K) (p : K) t

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.exponentMinusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerMPlusOneOfLinearAB
  _root_.OSR.Toolkit.productOfLinearPowersNAndP _root_.OSR.Toolkit.reciprocalOfBTimesMPlusOne _root_.OSR.Toolkit.threeLinearPowersByPartsBoundaryTerm _root_.OSR.Toolkit.derivativeOfLinearPower
  _root_.OSR.Toolkit.threeLinearPowersByPartsRemainingIntegrand _root_.OSR.Toolkit.negativeReciprocalOfBTimesMPlusOne _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm _root_.OSR.Toolkit.productOfLinearPowersMNMinusOneP
  _root_.OSR.Toolkit.cTimesFirstPlusDTimesSecondIntegral _root_.OSR.Toolkit.integrandsOfLinearFactorSplit _root_.OSR.Toolkit.productOfThreeLinearPowers _root_.OSR.Toolkit.integrandsWithMiddleLinearPowerLowered
  _root_.OSR.Rubi.Section01_01_01_03.integrandsLoweringFirstExponent _root_.OSR.Toolkit.linearABTimesLinearPowersKAndP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #19: one factor `a + b x = (a - c b / d) + (b / d) (c + d x)` is transferred. -/
theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.conditions
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.body
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a - c * (b * d⁻¹))).add (h2.const_mul (b * d⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_real : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_complex : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents
