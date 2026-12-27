module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.Lemmas.Provenance
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 0] -/
def rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int 0)]
  priority := 9261
  description := "rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 0]"
  provenance := Section01_02_01_03Version4_16.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#26"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hc0 : env "c" ≠ 0 := by intro h; simp [h] at hA0
  have hp0 : env "p" + 1 ≠ 0 := by intro h; simp [h] at hA0
  have hB0 : 2 * env "c" * env "d" + -1 * env "b" * env "e" ≠ 0 := by
    intro h; apply hA0.2; linear_combination h
  have he0 : env "e" ≠ 0 := by
    intro h
    have hd : env "d" = 0 := by
      have : env "c" * env "d" ^ 2 = 0 := by rw [h] at heq; linear_combination heq
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hc0
      · exact pow_eq_zero_iff (by norm_num) |>.1 h1
    apply hB0; rw [h, hd]; ring
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq1 : (q : 𝕜) + 1 ≠ 0 := by rw [← h_p]; exact hp0
  have em1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk0] at h
    first | exact h (by omega) | exact h.2 (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQ := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk1, hQ]
  · filter_upwards [hF] with w hw
    have hQ := hBody w hw
    simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk0, hQ, hA0]
  · simp only [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 := hBody t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body = (env "d" + env "e" * t) ^ k * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, eval, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result) =
        fun w => (env "g" * (env "c" * env "d" + -1 * env "b" * env "e") + env "c" * env "e" * env "f") * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "p" + 1) * (2 * env "c" * env "d" + -1 * env "b" * env "e"))⁻¹ + (-1 * env "e" * (env "m" * (env "g" * (env "c" * env "d" + -1 * env "b" * env "e") + env "c" * env "e" * env "f") + env "e" * (env "p" + 1) * (2 * env "c" * env "f" + -1 * env "b" * env "g"))) * (env "c" * (env "p" + 1) * (2 * env "c" * env "d" + -1 * env "b" * env "e"))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hQd : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1
      norm_num
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hDd
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    refine ((((hDp.const_mul _).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hQe : (env "a" + env "b" * t + env "c" * t ^ 2) = (env "d" + env "e" * t) * (env "c" * env "e" * t + -1 * env "c" * env "d" + env "b" * env "e") * (env "e" ^ 2)⁻¹ := by
      field_simp
      first | linear_combination heq | linear_combination -heq | linear_combination (-1) * heq
    rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel],
      zpow_add_one₀ hQ0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Dk
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Qp
    rw [hQe]
    rw [h_m, h_p] at *
    generalize hBe : 2 * env "c" * env "d" + -1 * env "b" * env "e" = Bv at hB0 ⊢
    field_simp
    subst hBe
    push_cast
    ring

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.Holds .real := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.Holds .complex := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #26: raising the exponent of the quadratic and lowering that of the linear factor. -/
theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, ⟨hc, hp⟩, hL⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K
    (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t))).const_mul ((g * (c * d + -(b * e)) + c * e * f) *
      (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)).add
    (hΦ.const_mul (-(e * (m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) *
      (2 * c * f + -(b * g))) * (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (2 * c * d + -(b * e)))
    (mul_ne_zero (mul_ne_zero hc hp) hL)
  generalize (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  linear_combination (-((f + g * t) * U * W)) * hk0 +
    k0 * (p + 1) * (2 * c * f + -(b * g)) * U * W * hX

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
