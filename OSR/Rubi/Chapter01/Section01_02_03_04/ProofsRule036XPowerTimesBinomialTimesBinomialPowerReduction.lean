module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_04.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules027To038OfXPowerTimesBinomialTimesPower
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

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

/-- rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy with the non-degeneracy conditions of its result -/
def rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.var "n"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))]
  independent := ["a", "c", "d", "e", "f", "p", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0), .int (.var "p"),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 9213
  description := "rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy with the non-degeneracy conditions of its result"
  provenance := Section01_02_03_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:38" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#38"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.body rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.result rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have emn : I.toInt? (env "m" + env "n") = some (k + j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emn' : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj' : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1 : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1' : I.toInt? (env "m" + 1 + -env "n") = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ej1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have gm := hc (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate])
  have hk : j - 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa [sub_eq_add_neg] using gm)
  have hA0 := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hk0 : ¬ k < 0 := by omega
  have hkj : ¬ k - j < 0 := by omega
  have hkj1 : ¬ k - j + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.body → (q < 0 → (env "a" + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hk0] at h
    first | exact h | exact h.2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h2 := hBody w hw
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hkj]
    first | done | exact h2 | exact fun h => h2 (by omega)
  · filter_upwards [hF] with w hw
    have h2 := hBody w hw
    simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hj1, hkj1, hA0]
    first | done | exact fun h => h2 (by omega)
  · simp only [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0' := hBody t hF.self_of_nhds
    have hQq : (env "a" + env "c" * (t ^ j) ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hQ0' h)
      · exact Or.inr (by omega)
    have hQq1 : (env "a" + env "c" * (t ^ j) ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hQq with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q * (env "a" * env "e" * (env "m" + -1 * env "n" + 1) + -1 * env "c" * env "d" * (env "m" + env "n" * (2 * env "p" + 1) + 1) * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.result) =
        fun w => env "e" * env "f" ^ (j - 1) * (env "f" * w) ^ (k - j + 1) * (env "a" + env "c" * (w ^ j) ^ 2) ^ (q + 1) * (env "c" * (env "m" + env "n" * (2 * env "p" + 1) + 1))⁻¹ + -1 * env "f" ^ j * (env "c" * (env "m" + env "n" * (2 * env "p" + 1) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t (Or.inr (by omega))
    have hQd : HasDerivAt (fun w => (env "a" + env "c" * (w ^ j) ^ 2)) (env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
      ((hY.pow 2).const_mul (env "c")).const_add (env "a")
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hQq1) hQd
    refine ((((hEp.const_mul (env "e" * env "f" ^ (j - 1))).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have za : ∀ (A : 𝕜) (x y : ℤ), 0 ≤ x → 0 ≤ y → A ^ (x + y) = A ^ x * A ^ y := by
      intro A x y hx hy
      lift x to ℕ using hx
      lift y to ℕ using hy
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have rk : (env "f" * t) ^ k = (env "f" * t) ^ (k - j) * (env "f" * t) ^ j := by rw [← za _ _ _ (by omega) (by omega)]; congr 1; ring
    have rk1 : (env "f" * t) ^ (k - j + 1) = (env "f" * t) ^ (k - j) * (env "f" * t) := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have rfj : env "f" ^ j = env "f" ^ (j - 1) * env "f" := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have rtj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [rk, rk1, Toolkit.zpow_add_one_of _ _ hQq]
    generalize (env "f" * t) ^ (k - j) = Ek
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ q = Qp
    rw [mul_zpow (env "f") t j, rfj, rtj]
    generalize t ^ (j - 1) = T1
    generalize env "f" ^ (j - 1) = F1
    simp only [h_m, h_n, h_p] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.Holds .real := rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.Holds .complex := rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #38: lowering the exponent of `f x` by `n`, `b = 0`. -/
theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.conditions
      rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.body
      rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.result rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, -, hc, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_add_mul_zpow_two_mul a c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_real : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_complex : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy_holds_complex_integer_exponents : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy, rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h5 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy_holds_complex : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy, rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h5 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy_holds_real : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy, rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h5 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy_holds_real_integer_exponents : rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy, rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h5 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents
