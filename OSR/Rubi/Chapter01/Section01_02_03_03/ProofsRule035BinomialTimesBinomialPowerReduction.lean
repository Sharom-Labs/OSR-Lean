module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_03.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction with NeQ[Multiply[2, a, n, Add[p, 1]], 0] -/
def rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.int 2) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.int 3) (.var "n"))) (.int 1))) (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "p"), .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9201
  description := "rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction with NeQ[Multiply[2, a, n, Add[p, 1]], 0]"
  provenance := Section01_02_03_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#27"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.conditions rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.result rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    have h' : I.lt ((q : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using gp
    exact_mod_cast (hlt _ _).1 h'
  have hj0 : j ≠ 0 := by intro h; simp [h_n, h] at hA0
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body → (j < 0 → w ≠ 0) ∧ (env "a" + env "c" * (w ^ j) ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, hk_n, hk_p, e2, e2', hsq] at h
    first | exact ⟨h.1, h.2.2 (by omega)⟩ | exact ⟨h.1.1, h.2.2 (by omega)⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two]
    exact ⟨h1, fun h => h1 (by omega), fun _ => h2⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two, Toolkit.toInt_neg_one, hA0]
    exact ⟨h1, fun h => h1 (by omega), fun _ => h2⟩
  · simp only [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hQ0⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht0 h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * (2 * env "n" * env "p" + 2 * env "n" + 1) + env "e" * (2 * env "n" * env "p" + 3 * env "n" + 1) * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body = (env "d" + env "e" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, eval, hk_n, hk_p, e2, e2', hsq]
    set W := (2 * env "a" * env "n" * (env "p" + 1))⁻¹ with hW_def
    have hWW : 2 * env "a" * env "n" * (env "p" + 1) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.result) =
        fun w => -1 * w * (env "d" + env "e" * w ^ j) * (env "a" + env "c" * (w ^ j) ^ 2) ^ (q + 1) * W + 1 * W * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t hx
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w ^ j)) (env "e" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hQd : HasDerivAt (fun w => (env "a" + env "c" * (w ^ j) ^ 2)) (env "c" * (2 * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t := by
      have := ((hY.pow 2).const_mul (env "c")).const_add (env "a")
      convert this using 1
      try (push_cast; ring)
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    have hX : HasDerivAt (fun w : 𝕜 => -1 * w) (-1 * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hDd).mul hQp).mul_const W).add (hΦ'.const_mul _)).congr_deriv ?_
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
    rw [zpow_add_one₀ hQ0]
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ q = Qp
    generalize t ^ (j - 1) = T1 at k1 ⊢
    generalize t ^ j = Y at k1 ⊢
    clear_value W
    simp only [h_n, h_p] at hWW ⊢
    norm_num
    linear_combination (Qp * (Y * env "e" + env "d")) * hWW +
      (-Qp * W * (2 * Y ^ 2 * env "c" * env "e" * (q : 𝕜) + 3 * Y ^ 2 * env "c" * env "e" + 2 * Y * env "c" * env "d" * (q : 𝕜) + 2 * Y * env "c" * env "d" + env "a" * env "e")) * k1

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.Holds .real := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.Holds .complex := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #27: raising the exponent of the trinomial, `b = 0`. -/
theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.conditions
      rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body
      rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.result rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, -, ⟨ha, hn0⟩, hp⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, hN2, hQ⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  have hy2 : HasDerivAt (fun v => P.pow v (2 * n)) (2 * n * P.pow t (2 * n) / t) t :=
    K.hasDerivAt_pow_div hN2.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul ((hy.const_mul (e)).const_add (d))).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * P.pow v (2 * n)) hQi.self_of_nhds
      ((hy2.const_mul c).const_add a))).const_mul (-(2 * a * n * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * a * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hQ0]
  generalize P.pow (a + c * P.pow t (2 * n)) p = W
  rw [(double_and_negative_power_values K combine hn1).2.2.1] at hQ0 ⊢
  generalize P.pow t n = y at *
  generalize hz : a + c * y ^ 2 = z at hQ0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = a + b x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_complex : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_real : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real_integer_exponents
