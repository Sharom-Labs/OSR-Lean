module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b x) (c + d x)^n (e + f x)^p, when d f (n + p + 2) ≠ 0 -/
def rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)]
  priority := 9111
  description := "∫ (a + b x) (c + d x)^n (e + f x)^p, when d f (n + p + 2) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#8"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨hC, hE⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
      hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hs)
  convert ((((K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hC0)).const_mul b).mul
    (K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 2)) (-1))).add
    (hΦ.const_mul ((a * d * f * (n + p + 2) + -(b * (d * e * (n + 1) + c * f * (p + 1)))) *
      P.pow (d * f * (n + p + 2)) (-1))) using 1
  generalize P.pow (d * f * (n + p + 2)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  generalize P.pow (c + d * t) n = Y, P.pow (e + f * t) p = Z
  linear_combination (-((a + b * t) * Y * Z)) * hi

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.conditions rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.body
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.result rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.productOfLinearPowersKAndP (.var "n")) (Toolkit.productOfLinearPowersKAndP (Toolkit.exponentPlusOne "n"))
    (Toolkit.linearRemainderAfterDivision "c" "d" "a" "b") (Toolkit.quotientOfVariables "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hp] at h0
  norm_num [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.productOfLinearPowersKAndP, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hn, hp, Toolkit.toInt_add_one hn, Toolkit.toInt_neg_one, hd]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ n h0.1, Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "c") _ (env "a") (env "b") t hd]
  ring

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.Holds .real :=
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.Holds .complex :=
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.body rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e_n1 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1] at hw ⊢ <;>
    first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1] at hw
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · left; tauto
      · right; omega
    have hC1 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      rcases hC0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hE0 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hE1 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hCd : HasDerivAt (fun w => env "c" + env "d" * w) (env "d" * 1) t := ((hasDerivAt_id' t).const_mul _).const_add _
    have hEd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f" * 1) t := ((hasDerivAt_id' t).const_mul _).const_add _
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC1) hCd
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) hEd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.result) =
        fun w => ((((env "b" * (env "c" + (env "d" * w)) ^ (j + 1)) * (env "e" + (env "f" * w)) ^ (k + 1)) * ((env "d" * env "f") * ((env "n" + env "p") + 2))⁻¹) + ((((((env "a" * env "d") * env "f") * ((env "n" + env "p") + 2)) + (((-1) * env "b") * (((env "d" * env "e") * (env "n" + 1)) + ((env "c" * env "f") * (env "p" + 1))))) * ((env "d" * env "f") * ((env "n" + env "p") + 2))⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hCp.const_mul _).mul hEp).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.zpow_add_one_of _ _ hC0]
    try rw [Toolkit.zpow_add_one_of _ _ hE0]
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1]
    simp only [h_n, h_p] at *
    push_cast
    first | (field_simp; ring)

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.Holds .real := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.Holds .complex := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #6: raising `p` by 1. -/
theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.conditions
      rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.body
        rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.result
      rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hk2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + 1) = W1 at *
  generalize P.pow (e + f * t) (p + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e + f * t) p = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hw1 : c * f + -(d * e) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents
