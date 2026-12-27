module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, e, Add[m, Multiply[n, Add[p, 1]], 1]], 0]; NeQ[Multiply[b1, b2, Add[m, Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  independent := ["a1", "b1", "a2", "b2", "c", "d", "e", "m", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)]
  priority := 9032
  description := "rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, e, Add[m, Multiply[n, Add[p, 1]], 1]], 0]; NeQ[Multiply[b1, b2, Add[m, Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#25"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.4 #25** with `a2 b1 + a1 b2 = 0` and `b1 b2 e (m + n (p + 1) + 1) ≠ 0`:
`(a1 + b1 x^(n/2))(a2 + b2 x^(n/2)) = a1 a2 + b1 b2 xⁿ`. -/
theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hn2 : env "non2" = env "n" * 2⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_neg_one] using h
  have hab : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW1 : (env "b1" * env "b2" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b1" * env "b2" * (env "m" + env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm] at h
  rcases hkh : I.toInt? (env "non2") with _ | h
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh, hkp] at h
  rcases hkn : I.toInt? (env "n") with _ | nn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh, hkp, hkn] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_h : env "non2" = (h : 𝕜) := (I.toInt?_eq _ _).1 hkh
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have h_n : env "n" = 2 * (h : 𝕜) := by
    rw [← h_h, hn2]; field_simp
  have hnn : nn = 2 * h := by
    have h1 : I.toInt? (env "n") = some (2 * h) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
    rw [hkn] at h1
    exact Option.some.inj h1
  subst hnn
  have eh : I.toInt? (env "n" * 2⁻¹) = some h := by rw [← hn2]; exact hkh
  have e1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have h2ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body →
      ((k < 0 → ¬env "e" = 0 ∧ ¬w = 0) ∧ (h < 0 → ¬w = 0) ∧ (q < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0)) ∧
        (q < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0) := by
    intro w hd
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkm, hkh, hkp, hkn] at hd
    exact ⟨hd.1.1, hd.1.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := hBody w hw
    simp [Defined, eval, hkm, hkp, eh, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨h0, h1, h2⟩, h1, h3⟩ | exact ⟨⟨h0, ⟨h1, h2⟩⟩, h1, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := hBody w hw
    have g0 : k + 1 < 0 → ¬env "e" = 0 ∧ ¬w = 0 := fun hh => h0 (by omega)
    have g2 : q + 1 < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0 := fun hh => h2 (by omega)
    have g3 : q + 1 < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0 := fun hh => h3 (by omega)
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkp, eh, e1, em1, Toolkit.toInt_neg_one, h2ne]
    exact ⟨⟨⟨⟨g0, h1, g2⟩, h1, g3⟩, hW1'⟩, hW2'⟩
  · simp only [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hE, hT, hA⟩, hB⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ h := by
      by_cases hh : h < 0
      · exact Or.inl (hT hh)
      · exact Or.inr (by omega)
    have hE0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases hh : k < 0
      · exact Or.inl (mul_ne_zero (hE hh).1 (hE hh).2)
      · exact Or.inr (by omega)
    have hE1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hA0 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hA hh)
      · exact Or.inr (by omega)
    have hB0 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hB hh)
      · exact Or.inr (by omega)
    have hA1 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hA0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hB1 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hB0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * (env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkm, hkp, eh, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body = (env "e" * t) ^ k * (env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q * (env "c" + env "d" * (t ^ h) ^ 2) := by
      simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, hkm, hkh, hkp, hkn]
      rw [show (2 * h) = h * 2 by ring, zpow_mul]
      norm_cast
      try simp
    set W1 := (env "b1" * env "b2" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1))⁻¹ with hW1_def
    set W2 := (env "b1" * env "b2" * (env "m" + env "n" * (env "p" + 1) + 1))⁻¹ with hW2_def
    have hU1 : (env "b1" * env "b2" * env "e" * (env "m" + env "n" * (env "p" + 1) + 1)) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b1" * env "b2" * (env "m" + env "n" * (env "p" + 1) + 1)) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) =
        fun w => env "d" * (env "e" * w) ^ (k + 1) * (env "a1" + env "b1" * w ^ h) ^ (q + 1) * (env "a2" + env "b2" * w ^ h) ^ (q + 1) * W1 + (-1 * (env "a1" * env "a2" * env "d" * (env "m" + 1) + -1 * env "b1" * env "b2" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1))) * W2 * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hkm, hkp, eh, e1, em1, Toolkit.toInt_neg_one, hW1_def, hW2_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow h t hx
    have hU1d : HasDerivAt (fun w => (env "a1" + env "b1" * w ^ h)) (env "b1" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU2d : HasDerivAt (fun w => (env "a2" + env "b2" * w ^ h)) (env "b2" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU1p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hU1d
    have hU2p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB1) hU2d
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) ((hasDerivAt_id' t).const_mul (env "e"))
    refine (((((hEp.const_mul (env "d")).mul hU1p).mul hU2p).mul_const W1).add (hΦ'.const_mul ((-1 * (env "a1" * env "a2" * env "d" * (env "m" + 1) + -1 * env "b1" * env "b2" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1))) * W2))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (h : 𝕜) * t ^ (h - 1) * t = (h : 𝕜) * t ^ h := by
      rcases em (h = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ h - 1 := by
          by_cases hh : h < 0
          · exact Or.inl (hT hh)
          · exact Or.inr (by omega)
        rw [show t ^ h = t ^ (h - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0, Toolkit.zpow_add_one_of _ _ hE0]
    generalize (env "a1" + env "b1" * t ^ h) ^ q = U1q
    generalize (env "a2" + env "b2" * t ^ h) ^ q = U2q
    generalize (env "e" * t) ^ k = Em
    generalize t ^ (h - 1) = T1 at k1 ⊢
    generalize t ^ h = Y at k1 ⊢
    clear_value W1 W2
    simp only [h_n, h_p, h_m] at hU1 hU2 ⊢
    push_cast
    linear_combination (Em * U1q * U2q * W1 * env "d" * env "e" * ((q : 𝕜) + 1) * (2 * Y * env "b1" * env "b2" + env "a1" * env "b2" + env "a2" * env "b1")) * k1 +
      (Em * U1q * U2q * W1 * Y * env "d" * env "e" * ((h : 𝕜) * (q : 𝕜) + (h : 𝕜) + (k : 𝕜) + 1)) * hab +
      (Em * U1q * U2q * Y ^ 2 * env "d" + (Em * U1q * U2q * env "a1" * env "a2" * env "d" * ((k : 𝕜) + 1)) * W2) * hU1 + (Em * U1q * U2q * env "c" - (Em * U1q * U2q * env "a1" * env "a2" * env "d" * ((k : 𝕜) + 1)) * env "e" * W1) * hU2

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .real := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .complex := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #25: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`. -/
theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions
      rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body
      rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, -, ⟨⟨⟨hb1, hb2⟩, -⟩, hs⟩, -⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hX, hN, hD⟩, -, hF⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (d * (b1 * b2 * e * (m + 2 * N * (p + 1) + 1))⁻¹)).add (hΦ.const_mul
    ((b1 * b2 * c * (m + 2 * N * (p + 1) + 1) + -(a1 * a2 * d * (m + 1))) *
      (b1 * b2 * (m + 2 * N * (p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one m hX0, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  generalize hs' : m + 2 * N * (p + 1) + 1 = s at hs ⊢
  field_simp
  rw [← hzD, ← hzF, ← hs']
  linear_combination (-X * U * V * d * y * (m + 1 + (p + 1) * N)) * h1

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_complex_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_complex : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_real : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy_holds_real_integer_exponents : rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h7 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule020XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents
