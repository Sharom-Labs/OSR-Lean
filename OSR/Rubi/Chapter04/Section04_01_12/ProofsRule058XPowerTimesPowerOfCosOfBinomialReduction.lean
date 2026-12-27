module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.Lemmas
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction with the non-degeneracy conditions of its result -/
def rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))), ("I2", .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"), .ne (.var "p") (.int (-2)), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 9184
  description := "rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction with the non-degeneracy conditions of its result"
  provenance := Section04_01_12.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:54" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#54"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.conditions rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.body rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.result rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA1
  have hA2 := hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA2
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hqq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    exact ord _ _ (by simpa using gp)
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn
    rw [h_n] at gn
    exact ord _ _ (by simpa using gn)
  have hk : 2 * j - 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm
    rw [h_n, h_m] at gm
    have := ord (2 * j - 1) k (by push_cast; simpa [sub_eq_add_neg] using gm)
    exact this
  have hq22 : q ≠ -2 := by
    have h := hc (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h; intro h0; apply h; rw [h_p, h0]; simp
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hq2 : q + 2 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hkj2 : ¬ k - j + 1 < 0 := by omega
  have ea : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ea' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq2 : I.toInt? (env "p" + 2) = some (q + 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.body → (q < 0 → I.cos (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, hk0, hj0] at h
    first | exact h | exact fun h' => h h' | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hM := hBody w hw
      simp [Defined, eval, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2]
      first | done | exact hM hq0 | exact fun h => hM (by omega) | exact ⟨hM hq0, hM hq0⟩
  · filter_upwards [hF] with w hw
    have hM := hBody w hw
    simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hA0, hA1, hA2]
    first | done | exact hM hq0 | exact ⟨hM hq0, hM hq0⟩ | exact fun h => hM (by omega) | exact ⟨fun h => hM (by omega), fun h => hM (by omega)⟩
  · simp only [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hM0' := hBody t hF.self_of_nhds
    have hM0 : I.cos (env "a" + env "b" * t ^ j) ≠ 0 := hM0' hq0
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ (q + 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k - 2 * j) * I.cos (env "a" + env "b" * t ^ j) ^ (q + 2)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.body = t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * (env "p" + 1) * (env "p" + 2))⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * (env "p" + 1))⁻¹ with hW1_def
    set Pv := ((env "p" + 1))⁻¹ with hPv_def
    have hU2 : (env "b" ^ 2 * env "n" ^ 2 * (env "p" + 1) * (env "p" + 2)) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simp_all)
    have hW1e : W1 = env "b" * env "n" * (env "p" + 2) * W2 := by
      rw [hW1_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hPve : Pv = env "b" ^ 2 * env "n" ^ 2 * (env "p" + 2) * W2 := by
      rw [hPv_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.result) =
        fun w => -1 * w ^ (k - j + 1) * I.sin (env "a" + env "b" * w ^ j) * I.cos (env "a" + env "b" * w ^ j) ^ (q + 1) * W1 + -1 * (env "m" + -1 * env "n" + 1) * w ^ (k - 2 * j + 1) * I.cos (env "a" + env "b" * w ^ j) ^ (q + 2) * W2 + (env "p" + 2) * Pv * Φ "I1" w + (env "m" + -1 * env "n" + 1) * (env "m" + -1 * 2 * env "n" + 1) * W2 * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ea, ea', eb, eb', ep1, ep1', eq1, eq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hPv_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr (by omega))).const_mul _).const_add _
    have hMd := HasDerivAt.comp t (hcs _) hin
    have hNd := HasDerivAt.comp t (hs _) hin
    have hX1 := hasDerivAt_zpow (k - 2 * j + 1) t (Or.inr (by omega))
    have hX2 := hasDerivAt_zpow (k - j + 1) t (Or.inr (by omega))
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hM0)) hMd
    have hMq2 := HasDerivAt.comp t (hasDerivAt_zpow (q + 2) _ (Or.inl hM0)) hMd
    refine (((((((hX2.const_mul (-1)).mul hNd).mul hMq1).mul_const W1).add (((hX1.const_mul _).mul hMq2).mul_const W2)).add
      (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show q + 2 - 1 = q + 1 by ring]
    have rM1 : I.cos (env "a" + env "b" * t ^ j) ^ (q + 1) = I.cos (env "a" + env "b" * t ^ j) ^ q * I.cos (env "a" + env "b" * t ^ j) := zpow_add_one₀ hM0 q
    have rM2 : I.cos (env "a" + env "b" * t ^ j) ^ (q + 2) = I.cos (env "a" + env "b" * t ^ j) ^ q * I.cos (env "a" + env "b" * t ^ j) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [show q + 2 = q + 1 + 1 by ring, zpow_add_one₀ hM0, zpow_add_one₀ hM0]
    rw [rM2, rM1]
    generalize I.cos (env "a" + env "b" * t ^ j) ^ q = Rm
    have za : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t ^ (a + b) = t ^ a * t ^ b := by
      intro a b ha hb
      lift a to ℕ using ha
      lift b to ℕ using hb
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have r1 : t ^ (k - 2 * j + 1) = t ^ (k - 2 * j) * t := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have r2 : t ^ (k - j) = t ^ (k - 2 * j) * t ^ j := by
      rw [← za _ _ (by omega) (by omega)]; congr 1; ring
    have r3 : t ^ (k - j + 1) = t ^ (k - 2 * j) * t ^ j * t := by
      rw [Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), r2]
    have r4 : t ^ k = t ^ (k - 2 * j) * t ^ j * t ^ j := by
      rw [← za _ _ (by omega) (by omega), ← za _ _ (by omega) (by omega)]; congr 1; ring
    have k1 : t ^ (j - 1) * t = t ^ j := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [r4, r3, r1, r2]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (k - 2 * j) = P0
    generalize t ^ (j - 1) = N1 at k1 ⊢
    generalize t ^ j = Xn at k1 ⊢
    rw [hW1e, hPve]
    clear_value W2 W1 Pv
    simp only [h_m, h_n, h_p] at hU2 ⊢
    push_cast
    linear_combination (C^2*P0*Rm*Xn^2 + N1*P0*Rm*S^2*Xn*t) * hU2 + (-N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)*t - 2*N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*t + P0*Rm*W2*Xn^2*env "b"^2*(j : 𝕜)^2*(q : 𝕜) + 2*P0*Rm*W2*Xn^2*env "b"^2*(j : 𝕜)^2 + P0*Rm*Xn^2) * hpt + (C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜)*(q : 𝕜) + 2*C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜) - C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2*(q : 𝕜) - 2*C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2 + C*P0*Rm*S*W2*env "b"*(j : 𝕜)*(q : 𝕜) + 2*C*P0*Rm*S*W2*env "b"*(j : 𝕜) + P0*Rm*S^2*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜) + 2*P0*Rm*S^2*W2*Xn*env "b"^2*(j : 𝕜)^2 + P0*Rm*S^2*Xn - P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜) - 2*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2) * k1

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.Holds .real :=
  rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.Holds .complex :=
  rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #54: splitting into two integrals. -/
theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.conditions
      rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.body rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.result
      rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, hi1, ho1, hi2, ho2, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨⟨⟨hn5, hn6⟩, hn7⟩, hn8⟩, hn9⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n))
    hd4.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + 2) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_complex : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction_holds_complex : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction_holds_real : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real_integer_exponents
