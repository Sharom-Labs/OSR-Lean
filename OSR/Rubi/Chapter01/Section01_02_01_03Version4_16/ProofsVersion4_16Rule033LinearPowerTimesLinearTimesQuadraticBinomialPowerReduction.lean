module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with NeQ[Multiply[c, Add[m, Multiply[2, p], 2]], 0]; NeQ[Multiply[e, Add[m, Multiply[2, p], 2]], 0] (numerically checked) -/
def rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 2),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)]
  priority := 9023
  description := "rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with NeQ[Multiply[c, Add[m, Multiply[2, p], 2]], 0]; NeQ[Multiply[e, Add[m, Multiply[2, p], 2]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:33" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#33"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #33** with `c d² + a e² = 0` and `c (m + 2 p + 2) ≠ 0 ≠ e (m + 2 p + 2)`. -/
theorem rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have heq : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hc1 : env "c" * (env "m" + 2 * env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hc2 : env "e" * (env "m" + 2 * env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he0 : env "e" ≠ 0 := left_ne_zero_of_mul hc2
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have e1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (j < 0 → ¬(env "d" + env "e" * w) = 0) ∧ (q < 0 → ¬(env "a" + env "c" * w ^ 2) = 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    first | exact h | exact ⟨h.1, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, hkm, hkp, Toolkit.toInt_two]
    exact hBody w hw
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    have g2 : q + 1 < 0 → ¬(env "a" + env "c" * w ^ 2) = 0 := fun h => h2 (by omega)
    simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkp, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hc1' := hc1
    have hc2' := hc2
    simp only [ne_eq, mul_eq_zero, not_or] at hc1' hc2'
    exact ⟨⟨⟨h1, g2⟩, hc1'⟩, hc2'⟩
  · simp only [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hB, hQ⟩ := hBody t hF.self_of_nhds
    have hB0 : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hB h)
      · exact Or.inr (by omega)
    have hQ0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hQ h)
      · exact Or.inr (by omega)
    have hQ1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hQ0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ j * (env "a" + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkm, hkp, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body = (env "d" + env "e" * t) ^ j * (env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    set W1 := (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ with hW1_def
    set W2 := (env "e" * (env "m" + 2 * env "p" + 2))⁻¹ with hW2_def
    set ei := (env "e")⁻¹ with hei_def
    have hU1 : env "c" * (env "m" + 2 * env "p" + 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hc1
    have hU2 : env "e" * (env "m" + 2 * env "p" + 2) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ hc2
    have hei : env "e" * ei = 1 := by rw [hei_def]; exact mul_inv_cancel₀ he0
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result) =
        fun w => env "g" * (env "d" + env "e" * w) ^ j * (env "a" + env "c" * w ^ 2) ^ (q + 1) * W1 + (env "m" * (env "d" * env "g" + env "e" * env "f") + 2 * env "e" * env "f" * (env "p" + 1)) * W2 * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkm, hkp, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hW1_def, hW2_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hBd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hQd : HasDerivAt (fun w => (env "a" + env "c" * w ^ 2)) (env "c" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
      convert this using 1
      norm_num
    have hBm := HasDerivAt.comp t (hasDerivAt_zpow j _ hB0) hBd
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hQ1) hQd
    refine ((((hBm.const_mul (env "g")).mul hQp).mul_const W1).add (hΦ'.const_mul ((env "m" * (env "d" * env "g" + env "e" * env "f") + 2 * env "e" * env "f" * (env "p" + 1)) * W2))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (j : 𝕜) * (env "d" + env "e" * t) ^ (j - 1) * (env "d" + env "e" * t) = (j : 𝕜) * (env "d" + env "e" * t) ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (hB h)
          · exact Or.inr (by omega)
        rw [show (env "d" + env "e" * t) ^ j = (env "d" + env "e" * t) ^ (j - 1) * (env "d" + env "e" * t) by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hQ0]
    generalize (env "d" + env "e" * t) ^ (j - 1) = Bm1 at k1 ⊢
    generalize (env "d" + env "e" * t) ^ j = Bm at k1 ⊢
    generalize (env "a" + env "c" * t ^ 2) ^ q = Qp
    clear_value W1 W2 ei
    simp only [h_m, h_p] at hU1 hU2 ⊢
    push_cast
    linear_combination (env "g" * W1 * Qp * ei * env "c" * (env "e" * t - env "d")) * k1 + (env "g" * W1 * Qp * (j : 𝕜) * Bm1 * ei) * heq +
      (-env "g" * W1 * Qp * (j : 𝕜) * Bm1 * env "e" * (env "a" + env "c" * t ^ 2) + env "g" * W1 * env "c" * Bm * Qp * (j : 𝕜) * t - Bm * Qp * (j : 𝕜) * env "d" * env "g" * env "c" * ((j : 𝕜) + 2 * (q : 𝕜) + 2) * W1 * W2) * hei +
      (env "g" * t * Bm * Qp - Bm * Qp * (j : 𝕜) * env "d" * env "g" * W2) * hU1 + (env "f" * Bm * Qp + Bm * Qp * (j : 𝕜) * env "d" * env "g" * env "c" * W1 * ei) * hU2

theorem rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #33: the residual version of #25. -/
theorem rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, ⟨hc, hn⟩, he, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)).add
    (hΦ.const_mul ((m * (d * g + e * f) + 2 * e * f * (p + 1)) * (e * (m + 2 * p + 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e * (m + 2 * p + 2))
    (mul_ne_zero he hn)
  generalize (e * (m + 2 * p + 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  have hk : c * k0 = e * k1 := by linear_combination (e * k1) * hk0 - (c * k0) * hk1
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX +
    (m * (d * g + e * f) + 2 * e * f * (p + 1)) * U * W * hk

theorem rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "m") (.int 2)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "m") (.int 2)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "m") (.int 2)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "m") (.int 2)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule033LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents
