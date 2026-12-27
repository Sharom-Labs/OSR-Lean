module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.IntegerLiterals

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  have hmn2 : env "mn2" = 2 * env "mn" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn"))) (by simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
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
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_⟩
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
  · simp only [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "b" * w ^ j + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2]
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, hw0, hQ, h2]
      done
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1)
    rw [hfun, heq]
    simpa [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting] using hΦ

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule050TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body rubi01_02_03_03Rule050TwoBinomialPowersRewriting.result rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have hmn2 : env "mn2" = -2 * env "n" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n"))) (by simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn2 : I.toInt? (env "mn2") = some (-(2 * j)) := (I.toInt?_eq _ _).2 (by rw [hmn2, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-2 * env "n" * env "p") = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(2 * env "n" * env "p")) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn2 : I.toInt? (-(env "n" * env "p" * 2)) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn3 : I.toInt? (-(2 * (env "n" * env "p"))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn4 : I.toInt? (-(env "n" * (env "p" * 2))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "c" * (w ^ (2 * j))⁻¹ = (w ^ (2 * j))⁻¹ * (env "c" + env "a" * w ^ (2 * j)) := by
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
  · simp only [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2]
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, hw0, hQ, h2]
      done
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule050TwoBinomialPowersRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1)
    rw [hfun, heq]
    simpa [rubi01_02_03_03Rule050TwoBinomialPowersRewriting] using hΦ

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.Holds .real := rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.Holds .complex := rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.Holds .real := rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.Holds .complex := rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #41: `a + b x^(-n) + c x^(-2 n) = x^(-2 n) (c + b x^n + a x^(2 n))`. -/
theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.conditions
      rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body
      rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "mn" = mn, env "mn2" = mn2 at *
  obtain ⟨rfl, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x (2 * -n) =
      P.pow x n ^ (-2 : ℤ) * (c + b * P.pow x n + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [mul_neg, h1, h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(2 * n * k) = ((0 : ℤ) : 𝕜) + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + b * P.pow x n + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #42: `a + c x^(-2 n) = x^(-2 n) (c + a x^(2 n))`. -/
theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule050TwoBinomialPowersRewriting.conditions
      rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body
      rubi01_02_03_03Rule050TwoBinomialPowersRewriting.result rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "mn2" = mn2 at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (-(2 * n)) =
      P.pow x n ^ (-2 : ℤ) * (c + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(2 * n * k) = ((0 : ℤ) : 𝕜) + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

end

end OSR.Rubi
