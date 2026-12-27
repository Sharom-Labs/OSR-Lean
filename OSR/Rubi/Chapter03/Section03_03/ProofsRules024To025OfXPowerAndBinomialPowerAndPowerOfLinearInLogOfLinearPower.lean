module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[g, r, Add[q, 1]], 0]; NeQ[n, 0] -/
def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "q") (.int (-1)),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9003
  description := "rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[g, r, Add[q, 1]], 0]; NeQ[n, 0]"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#22"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.conditions rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.body rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.result rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals := by
  intro env hc t hF
  have hmq := (hc (.eq (.var "m") (.var "q")) (by simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting])).2.2
  simp [eval] at hmq
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, hkq] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, hkp] at h
  have key : ∀ w : 𝕜, w ≠ 0 → w ^ kq * (env "f" + env "g" * w⁻¹) ^ kq = (env "g" + env "f" * w) ^ kq :=
    fun w hw => by rw [← mul_zpow]; congr 1; field_simp; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp] at hw ⊢
    have hw0 : w ≠ 0 := by tauto
    refine ⟨fun hk h0 => ?_, by tauto⟩
    have h1 : env "f" + env "g" * w⁻¹ = 0 := by
      rw [show env "f" + env "g" * w⁻¹ = (env "g" + env "f" * w) * w⁻¹ by field_simp; ring,
        h0, zero_mul]
    tauto
  · exact Eventually.of_forall fun _ => by simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, assignmentWithIntegralValues]
  · simp only [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht0 : t ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I] at h
      tauto
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp]
    exact Or.inl (key t ht0).symm

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_real_integer_exponents : rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.Holds .real := rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_complex_integer_exponents : rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.Holds .complex := rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.3 #22** with `m = r - 1`, `g r (q + 1) ≠ 0`, `n ≠ 0` and `p > 0`, over ℝ:
`d/dx (f + g xʳ)^(q+1) = (q + 1) g r x^(r-1) (f + g xʳ)^q`. -/
theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body
    rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "g" * env "r" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmr : env "m" = env "r" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkr : intValue? (env "r") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr] at h
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq] at h
  rcases hkn : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn] at h
  rcases hkp : intValue? (env "p") with _ | s
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_r : env "r" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have h_q : env "q" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_p : env "p" = (s : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hkj : k = j - 1 := by
    have : (k : ℝ) = (j : ℝ) - 1 := by rw [← h_m, ← h_r, hmr]; ring
    exact_mod_cast this
  subst hkj
  have hs : 0 < s := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((s : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hi0 : i ≠ 0 := by
    intro h; apply hn0; rw [h_n, h]; simp
  have hq1 : q + 1 ≠ 0 := by
    intro h; apply hW; rw [h_q, show (q : ℝ) = -1 by exact_mod_cast (by omega : q = -1)]; ring
  have hs0 : ¬ s < 0 := by omega
  have hs1 : ¬ s - 1 < 0 := by omega
  have e1 : intValue? (env "q" + 1) = some (q + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have e2 : intValue? (env "p" + -1 * 1) = some (s - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : intValue? (env "p" + -1) = some (s - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hBne : ∀ w, 0 < env "c" * (env "d" + env "e" * w) ^ i → env "d" + env "e" * w ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp, hs0] at hw
    simp [Defined, eval, FieldInterpretation.real, hkr, hkn, e1, e2, e2', hm1, hs1]
    exact ⟨⟨⟨hw.1.2.1, fun h => hw.1.2.2 (by omega)⟩, hw.2⟩, hBne w hw.2.2⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp, hs0] at hw
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkr, hkn, hkp, e1, hm1, hs0]
    exact ⟨⟨⟨hw.1.2.1, fun h => hw.1.2.2 (by omega)⟩, hw.2⟩, hW'⟩
  · simp only [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp, hs0] at hw
    obtain ⟨⟨-, hj0, hV⟩, -, hpos⟩ := hw
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hV0 : (env "f" + env "g" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hV h)
      · exact Or.inr (by omega)
    have hV1 : (env "f" + env "g" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hV0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t ^ j) ^ (q + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (s - 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkr, hkn, e1, e2, e2', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = t ^ (j - 1) * (env "f" + env "g" * t ^ j) ^ q * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ s := by
      simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp]
    set Wi := (env "g" * env "r" * (env "q" + 1))⁻¹ with hWi_def
    have hWW : env "g" * env "r" * (env "q" + 1) * Wi = 1 := by rw [hWi_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w ^ j) ^ (q + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ^ s * Wi + -1 * env "b" * env "e" * env "n" * env "p" * Wi * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkr, hkn, hkp, e1, hm1, hWi_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hVd : HasDerivAt (fun w => (env "f" + env "g" * w ^ j)) (env "g" * ((j : ℝ) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "g")).const_add (env "f")
    have hVq := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hV1) hVd
    have hBd : HasDerivAt (fun w => env "d" + env "e" * w) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hBd
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    have hΛs := HasDerivAt.comp t (hasDerivAt_zpow s _ (Or.inr (by omega))) hΛ
    refine (((hVq.mul hΛs).mul_const Wi).add (hΦ'.const_mul (-1 * env "b" * env "e" * env "n" * env "p" * Wi))).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hV2 : (env "f" + env "g" * t ^ j) ^ (q + 1) = (env "f" + env "g" * t ^ j) ^ q * (env "f" + env "g" * t ^ j) := Toolkit.zpow_add_one_of _ _ hV0
    have hΛ2 : (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ s = (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (s - 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hV2, hΛ2, div_eq_mul_inv]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (s - 1) = L1
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lv
    generalize (env "f" + env "g" * t ^ j) ^ q = Vq
    generalize t ^ (j - 1) = P
    generalize (env "d" + env "e" * t)⁻¹ = Bi
    clear_value Wi
    simp only [h_r, h_q, h_n, h_p] at hWW ⊢
    push_cast
    linear_combination (Vq * P * L1 * Lv) * hWW

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.3 #22: raising `q` by 1 and lowering `p` by 1. -/
theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbf.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => f + g * P.pow v r) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbf.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbe.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbd.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbf0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbf0)).symm
  have hp2 : P.pow (f + g * P.pow t r) (q + 1) = P.pow (f + g * P.pow t r) q * (f + g * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize P.pow (f + g * P.pow t r) (q + 1) = W3 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * P.pow t r) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize P.pow t (r + (-1)) = W6 at *
  generalize P.pow t r = W7 at *
  generalize hz3 : f + g * W7 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz4 hz6
  grind

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real : rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
