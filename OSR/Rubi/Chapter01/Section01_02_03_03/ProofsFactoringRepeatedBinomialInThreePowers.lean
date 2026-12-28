module
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules057To060WithPowersOfBinomialByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Factoring repeated binomial in three powers -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder : CalculusRule :=
  { rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate with
    id := "integration.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

section

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unnecessarySeqFocus false

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.conditions rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.body rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.result rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.integrals := by
  intro env hc t hF
  have heq : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_q : I.toInt? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, Defined, eval, hk_q, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, Defined, eval, hk_q, hk_n, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at h
  rcases hk_r : I.toInt? (env "r") with _ | kr
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, Defined, eval, hk_q, hk_n, hk_r, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, Defined, eval, hk_q, hk_n, hk_r, hk_p, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_q : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have epq : I.toInt? (env "p" + env "q") = some (k + kq) := (I.toInt?_eq _ _).2 (by rw [h_p, h_q]; push_cast; ring)
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) = (env "d" + env "e" * w ^ j) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) := by
    intro w
    field_simp
    first | linear_combination (-(w ^ j)) * heq | linear_combination (w ^ j) * heq | linear_combination (-(w ^ j) * env "d" * env "e") * heq | linear_combination (w ^ j * env "d" * env "e") * heq
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.body →
      (j < 0 → w ≠ 0) ∧ (kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0) ∧ (kr < 0 → (env "f" + env "g" * w ^ j) ≠ 0) ∧ (k < 0 → (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, Defined, eval, hk_q, hk_n, hk_r, hk_p, e2, hsq, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, List.mem_cons, List.not_mem_nil, or_false, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hD : k + kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0 := by
      intro h
      by_cases hq : kq < 0
      · exact h2 hq
      · have := h4 (by omega); rw [hQ w] at this; exact left_ne_zero_of_mul this
    have hE : k < 0 → (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) ≠ 0 := by
      intro h; have := h4 h; rw [hQ w] at this; exact right_ne_zero_of_mul this
    simp [Defined, eval, hk_n, hk_r, hk_p, epq, Toolkit.toInt_neg_one, hd, he]
    exact ⟨⟨⟨h1, hD⟩, h1, h3⟩, h1, hE⟩
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, Defined, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]
  · simp only [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, List.mem_cons, List.not_mem_nil, or_false, forall_eq, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, eval, assignmentWithIntegralValues, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := hBody t hF.self_of_nhds
    have hadd : (env "d" + env "e" * t ^ j) ^ (k + kq) = (env "d" + env "e" * t ^ j) ^ k * (env "d" + env "e" * t ^ j) ^ kq := by
      by_cases hD0 : (env "d" + env "e" * t ^ j) = 0
      · have hkq : 0 ≤ kq := by by_contra h; exact h2 (by omega) hD0
        have hk' : 0 ≤ k := by
          by_contra h
          have := h4 (by omega); rw [hQ t, hD0, zero_mul] at this; exact this rfl
        rcases em (k + kq = 0) with h0 | h0
        · have : k = 0 := by omega
          have : kq = 0 := by omega
          subst_vars; simp
        · exact zpow_add' (Or.inr (Or.inl h0))
      · exact zpow_add₀ hD0 _ _
    have key : (env "d" + env "e" * t ^ j) ^ (k + kq) * (env "f" + env "g" * t ^ j) ^ kr * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ j) ^ k = (env "d" + env "e" * t ^ j) ^ kq * (env "f" + env "g" * t ^ j) ^ kr * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ k := by
      rw [hQ t, mul_zpow, hadd]
      ring
    simpa [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, eval, hk_q, hk_n, hk_r, hk_p, e2, epq, hsq, Toolkit.toInt_neg_one, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] using key

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_real_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.Holds .real := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_complex_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.Holds .complex := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.conditions
      rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.body
      rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.result rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_real : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

private theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_off_all_cuts : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_complex : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder_holds_off_all_cuts

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n2" ∨ key = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.conditions := by
  norm_num [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingWithIntegralFactorOrder, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

  exact ⟨1, by norm_num⟩

end OSR.Rubi
