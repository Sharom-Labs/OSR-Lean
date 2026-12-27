module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_03.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_01_03_03Rule007TwoBinomialPowersReduction with NeQ[Multiply[a, n, Add[p, 1]], 0]; NeQ[Multiply[a, Add[p, 1]], 0] -/
def rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "q")) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0), .gt (.var "q") (.int 0), .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9271
  description := "rubi01_01_03_03Rule007TwoBinomialPowersReduction with NeQ[Multiply[a, n, Add[p, 1]], 0]; NeQ[Multiply[a, Add[p, 1]], 0]"
  provenance := Section01_01_03_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.conditions rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.result rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have gq := hc (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate])
  rcases hk_p : I.toInt? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p, hk_n] at h
  rcases hk_q : I.toInt? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p, hk_n, hk_q] at h
  have h_p : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_q : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  have hkq : 0 < kq := by
    simp only [Condition.Holds, Defined, eval, true_and] at gq
    rw [h_q] at gq
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((kq : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using gq
    exact_mod_cast (hlt _ _).1 h'
  have ep1 : I.toInt? (env "p" + 1) = some (kp + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "q" + -1 * 1) = some (kq - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have eq1' : I.toInt? (env "q" + -1) = some (kq - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hq0 : ¬ kq < 0 := by omega
  have hq1 : ¬ kq - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body → (j < 0 → w ≠ 0) ∧ (kp < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq0] at h
    first | exact ⟨h.1.1, h.1.2⟩ | exact ⟨h.1, h.2.1⟩ | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq1]
    first | exact ⟨⟨h1, fun h => h2 (by omega)⟩, h1⟩ | exact ⟨h1, fun h => h2 (by omega), h1⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq0, hA0]
    first | exact ⟨⟨h1, fun h => h2 (by omega)⟩, h1⟩ | exact ⟨h1, fun h => h2 (by omega), h1⟩
  · simp only [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hA0'⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht0 h)
      · exact Or.inr (by omega)
    have hAk : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ kp := by
      by_cases h : kp < 0
      · exact Or.inl (hA0' h)
      · exact Or.inr (by omega)
    have hAk1 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ kp + 1 := by
      rcases hAk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ (kp + 1) * (env "c" + env "d" * t ^ j) ^ (kq - 1)) t := by
      convert hΦ using 1
      simp [eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body = (env "a" + env "b" * t ^ j) ^ kp * (env "c" + env "d" * t ^ j) ^ kq := by
      simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one]
    set W1 := (env "a" * env "n" * (env "p" + 1))⁻¹ with hW1_def
    have hW2e : (env "a" * (env "p" + 1))⁻¹ = env "n" * W1 := by
      rw [hW1_def]; casesm* _ ∧ _; field_simp
    have hU : env "a" * env "n" * (env "p" + 1) * W1 = 1 := by
      rw [hW1_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.result) =
        fun w => -1 * w * (env "a" + env "b" * w ^ j) ^ (kp + 1) * (env "c" + env "d" * w ^ j) ^ kq * W1 + -1 * env "c" * env "q" * (env "n" * W1) * Φ "I1" w := by
      funext w
      rw [← hW2e]
      simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, eval, assignmentWithIntegralValues, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hW1_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t hx
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hCd : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ hAk1) hAd
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow kq _ (Or.inr (by omega))) hCd
    have hX : HasDerivAt (fun w : 𝕜 => -1 * w) (-1 * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hAp).mul hCp).mul_const W1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht0 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hAk, show (env "c" + env "d" * t ^ j) ^ kq = (env "c" + env "d" * t ^ j) ^ (kq - 1) * (env "c" + env "d" * t ^ j) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * t ^ j) ^ kp = Ap
    generalize (env "c" + env "d" * t ^ j) ^ (kq - 1) = Cq1
    generalize t ^ (j - 1) = T1 at k1 ⊢
    generalize t ^ j = Y at k1 ⊢
    clear_value W1
    simp only [h_p, h_n, h_q] at hU heq ⊢
    push_cast
    linear_combination (Ap*Cq1*(Y*env "d" + env "c")) * hU + (-Ap*Cq1*W1*Y*env "b"*env "d"*(kp : 𝕜) - Ap*Cq1*W1*Y*env "b"*env "d"*(kq : 𝕜) - Ap*Cq1*W1*Y*env "b"*env "d" - Ap*Cq1*W1*env "a"*env "d"*(kq : 𝕜) - Ap*Cq1*W1*env "b"*env "c"*(kp : 𝕜) - Ap*Cq1*W1*env "b"*env "c") * k1 + (-Ap*Cq1*W1*Y^2*env "b"*env "d" - Ap*Cq1*W1*Y*env "b"*env "c" - Ap*Cq1*W1*env "a"*(Y*env "d" + env "c")) * heq

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.Holds .real := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.Holds .complex := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #5: raising the exponent of `a + b x^n`, when `n (p + q + 1) + 1 = 0`. -/
theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.conditions
      rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body
      rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.result rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, -, ⟨⟨ha, hn0⟩, hp⟩, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hC.self_of_nhds)).const_mul (-(a * n * (p + 1))⁻¹)).add
    (h1.const_mul (-(c * q * (a * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (U * V * (a + b * y) * (c + d * y)) * hrel

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_complex_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_complex : rubi01_01_03_03Rule007TwoBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_real : rubi01_01_03_03Rule007TwoBinomialPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_real_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real_integer_exponents
