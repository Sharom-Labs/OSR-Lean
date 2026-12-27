module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02.Lemmas
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction with NeQ[b, 0]; NeQ[n, 0] -/
def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n", "mn", "p"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "p"), .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9161
  description := "rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction with NeQ[b, 0]; NeQ[n, 0]"
  provenance := Section03_02.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:2" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#2"

/-- `d/dw log (e Aⁿ C^m) = n b/A + m d/C` for linear `A`, `C`, where the argument is
positive and `n, m ≠ 0`. -/
theorem Section03_02_01.hasDerivAt_log_mul_two_linear_powers (e a b c d : ℝ) (n m : ℤ) (t : ℝ) (hn : n ≠ 0) (hm : m ≠ 0)
    (h : 0 < e * (a + b * t) ^ n * (c + d * t) ^ m) :
    a + b * t ≠ 0 ∧ c + d * t ≠ 0 ∧
    HasDerivAt (fun w => Real.log (e * (a + b * w) ^ n * (c + d * w) ^ m))
      ((n : ℝ) * b * (a + b * t)⁻¹ + (m : ℝ) * d * (c + d * t)⁻¹) t := by
  have hA : a + b * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow n hn, mul_zero, zero_mul] at h
    exact lt_irrefl 0 h
  have hC : c + d * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow m hm, mul_zero] at h
    exact lt_irrefl 0 h
  have he : e ≠ 0 := by rintro rfl; simp at h
  refine ⟨hA, hC, ?_⟩
  have hAd : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hCd : HasDerivAt (fun w => c + d * w) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have hAp := (hasDerivAt_zpow n _ (Or.inl hA)).comp t hAd
  have hCp := (hasDerivAt_zpow m _ (Or.inl hC)).comp t hCd
  have hg := ((hAp.const_mul e).mul hCp).log h.ne'
  convert hg using 1
  all_goals first
    | (funext w; simp [Function.comp_def]; done)
    | (simp only [Function.comp_def, Pi.mul_apply]
       rw [zpow_sub_one₀ hA, zpow_sub_one₀ hC]
       have hAp0 := zpow_ne_zero n hA
       have hCq0 := zpow_ne_zero m hC
       generalize a + b * t = A at *
       generalize c + d * t = C at *
       field_simp
       try ring)

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.conditions rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.body rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.result rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_n : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hnm := hc (.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hnm
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_mn : intValue? (env "mn") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n, hk_mn] at h
  have h_mn : env "mn" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_mn
  rcases hk_p : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n, hk_mn, hk_p] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hg_p := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate])
  have hkpos : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_p
    rw [h_p] at hg_p
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((k : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_p
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hi0 : i ≠ 0 := by intro h; apply hN_n; rw [h_n, h]; simp
  have hji : j = -i := by
    have : (j : ℝ) = -(i : ℝ) := by rw [← h_mn, ← h_n]; linear_combination hnm
    exact_mod_cast this
  subst hji
  have e1 : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.body →
      0 < (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹) := by
    intro w h
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n, hk_mn, hk_p, hk0, -Real.log_eq_zero] at h
    first | exact h.2 | exact h.1.2
  have hAC : ∀ w, 0 < (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    have h' : 0 < env "e" * (env "a" + env "b" * w) ^ i * (env "c" + env "d" * w) ^ (-i) := by rwa [zpow_neg]
    obtain ⟨h1, h2, -⟩ := Section03_02_01.hasDerivAt_log_mul_two_linear_powers (env "e") (env "a") (env "b") (env "c") (env "d") i (-i) w hi0 (by omega) h'
    exact ⟨h1, h2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hpw := hD w hw
    obtain ⟨hA, hC⟩ := hAC w hpw
    simp [Defined, eval, FieldInterpretation.real, hm1, hk_n, e1, e1', hk1, hA, hC, hpw, zpow_ne_zero i hA, zpow_ne_zero i hC, -Real.log_eq_zero]
  · filter_upwards [hF] with w hw
    have hpw := hD w hw
    obtain ⟨hA, hC⟩ := hAC w hpw
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_n, hk_p, hk0, hA, hC, hpw, hb, zpow_ne_zero i hA, zpow_ne_zero i hC, -Real.log_eq_zero]
  · simp only [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hpt := hD t hF.self_of_nhds
    obtain ⟨hA, hC⟩ := hAC t hpt
    have hpt' : 0 < env "e" * (env "a" + env "b" * t) ^ i * (env "c" + env "d" * t) ^ (-i) := by rwa [zpow_neg]
    obtain ⟨-, -, hL⟩ := Section03_02_01.hasDerivAt_log_mul_two_linear_powers (env "e") (env "a") (env "b") (env "c") (env "d") i (-i) t hi0 (by omega) hpt'
    have hfe : (fun w => Real.log (env "e" * (env "a" + env "b" * w) ^ i * (env "c" + env "d" * w) ^ (-i))) = fun w => Real.log (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹) := by
      funext w; rw [zpow_neg]
    rw [hfe] at hL
    have hΦ' : HasDerivAt (Φ "I1") ((env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ (k - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hm1, hk_n, e1, e1', -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.body = (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ k := by
      simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, hm1, hk_n, hk_mn, hk_p, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.result) =
        fun w => (env "a" + env "b" * w) * (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹)) ^ k * (env "b")⁻¹ +
          -1 * env "B" * env "n" * env "p" * (env "b" * env "c" + -1 * env "a" * env "d") * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_n, hk_p, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hΛ := (hL.const_mul (env "B")).const_add (env "A")
    have hΛk := HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hΛ
    refine (((hAd.mul hΛk).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have hk' : (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ k = (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ (k - 1) * (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) := by
      rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hk']
    simp only [h_n, h_p] at *
    generalize (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ (k - 1) = Lk
    generalize (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) = Lm
    generalize hAe : (env "a" + env "b" * t) = A at hA ⊢
    generalize hCe : (env "c" + env "d" * t) = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.1 #3: rewriting as the same integral. -/
theorem rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.conditions
      rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.body rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.result
      rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "u0" = u0, env "u1" = u1, env "n" = n,
      env "v0" = v0, env "v1" = v1, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := u0 + u1 * x) (e := (k1 : 𝕜)) (r := (u0 + u1
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : (v0 + v1 * x) ^ (-k1) = ((v0 + v1
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := -(k1 : 𝕜)) (r := ((v0 + v1
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := (k1 : 𝕜)) (r := (v0 + v1
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H9 H10 ⊢
  exact ⟨⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))⟩, H9⟩, H10⟩

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "d" = d, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : mn = -n := by linear_combination hq1
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2]
  have hx1 : P.pow (c + d * x) (-n) ≠ 0 := (L.pow_ne H9)
  have ha1 : e * P.pow (a + b * x) n * (P.pow (c + d * x) (-n))⁻¹⁻¹ = e * P.pow (a + b * x) n
      * P.pow (c + d * x) (-n) := by field_simp
  simp only [ha1]
  exact ⟨⟨⟨⟨H8, hp1.1, inv_ne_zero ((L.pow_ne H9))⟩, H10⟩, H11⟩, trivial⟩

theorem rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
