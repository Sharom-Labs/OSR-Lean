module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  have hmn2 : env "mn2" = 2 * env "mn" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn"))) (by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have emn2 : I.toInt? (env "mn2") = some (-(2 * j)) := (I.toInt?_eq _ _).2 (by rw [hmn2, hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-2 * env "n" * env "p") = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(2 * env "n" * env "p")) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn2 : I.toInt? (-(env "n" * env "p" * 2)) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn3 : I.toInt? (-(2 * (env "n" * env "p"))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn4 : I.toInt? (-(env "n" * (env "p" * 2))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) ∧ (mm < 0 → w ≠ 0) := by
    intro w h
    simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * (w ^ (2 * j))⁻¹ = (w ^ (2 * j))⁻¹ * (env "c" + env "b" * w ^ j + env "a" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "b" * w ^ j + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2, h4]
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, hw0, hQ, h2]
      done
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1)
    rw [hfun, heq]
    simpa [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] using hΦ

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.Holds .real := rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.Holds .complex := rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #92: `a + b x^(-n) + c x^(-2 n) = x^(-2 n) (c + b x^n + a x^(2 n))`. -/
theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions
      rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body
      rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "mn" = mn, env "mn2" = mn2 at *
  obtain ⟨rfl, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x (2 * -n) =
      P.pow x n ^ (-2 : ℤ) * (c + b * P.pow x n + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [mul_neg, h1, h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(2 * n * k) = m + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + b * P.pow x n + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := -2 * mn) (r := (P.pow x mn ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + mn * (k1 : 𝕜)) (r := P.pow x m
      * P.pow x mn ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * mn) (r := (P.pow x mn)⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H13 ⊢
  have hn1 : P.pow x mn * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x mn) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x mn = (P.pow x mn * e + d) by ring, ])
  have hx1 : P.pow x mn ≠ 0 := (L.pow_ne H10)
  have hn2 : e + d * (P.pow x mn)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x mn)⁻¹ = ((P.pow x mn
        * e + d)) / (P.pow x mn) by (generalize P.pow x mn = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x mn ^ (-k1) = (P.pow x mn ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x mn)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1 * (P.pow x mn ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x mn)⁻¹ = (P.pow x mn * e + d)
          * P.pow x mn ^ (-1 : ℤ) by (generalize P.pow x mn = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x mn), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp5.1⟩, hp1.1, H13⟩, ?_⟩
  have hx2 : P.pow x mn ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x mn = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize P.pow (a + c * (X2 ^ 2)⁻¹) p = X4 at *
  generalize (X2 * e + d) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
