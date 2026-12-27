module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_04.Lemmas.Provenance
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3] -/
def rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 3)]
  priority := 9311
  description := "rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3]"
  provenance := Section01_02_02_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#59"

/-- rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3] -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 3)]
  priority := 9312
  description := "rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3]"
  provenance := Section01_02_02_04.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#60"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 3)) (by simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 3 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hD : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 4 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hk0, hq0, Toolkit.toInt_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hA]
  · simp only [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 4) * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => -1 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + env "d" ^ 2 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 4) * (env "f" * t) ^ (4 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 4) (n := ((4 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.zpow_add_one_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 4) = Ek
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have gm := hc (.gt (.var "m") (.int 3)) (by simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 3 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hD : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 4 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      (env "a" + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hk0, hq0, Toolkit.toInt_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, hA]
  · simp only [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 4) * (env "d" + -1 * env "e" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 4) * (env "a" + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hk_m, hk_p, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => -1 * env "a" * env "f" ^ 4 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + env "d" ^ 2 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four_eq_some, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 4) * (env "f" * t) ^ (4 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 4) (n := ((4 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.zpow_add_one_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 4) = Ek
    generalize (env "a" + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #59: one division step by `d + e x^2`. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #60: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(a * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
