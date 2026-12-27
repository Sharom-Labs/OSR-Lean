module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "d") (.int 0)]
  priority := 9104
  description := "rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:18" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#18"

/-- rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05 with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "d") (.int 0)]
  priority := 9105
  description := "rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05 with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:17" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #18** with `d ≠ 0`: `(d + e xʳ)/x - e xʳ⁻¹ = d/x`.** -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.conditions rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "q" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2 : I.toInt? (env "r" + -1 * 1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have e2' : I.toInt? (env "r" + -1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t ^ l)) ^ (k + 1) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((t ^ (l + ((-1) * 1)) * (env "d" + (env "e" * t ^ l)) ^ k) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body = (((env "d" + (env "e" * t ^ l)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹) := by
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have ht0 : t ≠ 0 := by simp_all
    have hD0 : (env "d" + (env "e" * t ^ l)) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (fun h' => by simp_all)
      · exact Or.inr (by omega)
    rw [Toolkit.zpow_add_one_of _ _ hD0, show l + -1 * 1 = l - 1 by ring, zpow_sub_one₀ ht0]
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t ^ l)) ^ k = Y
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t ^ l = Xr
    generalize t⁻¹ = xi
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Y * Lp * xi) * hd

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .complex :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **3.1.5 #17** with `d ≠ 0`: `(d + e xʳ)/x - e xʳ⁻¹ = d/x`.** -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.conditions rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "q" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2 : I.toInt? (env "r" + -1 * 1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have e2' : I.toInt? (env "r" + -1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t ^ l)) ^ (k + 1) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((t ^ (l + ((-1) * 1)) * (env "d" + (env "e" * t ^ l)) ^ k) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body = (((env "d" + (env "e" * t ^ l)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹) := by
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have ht0 : t ≠ 0 := by simp_all
    have hD0 : (env "d" + (env "e" * t ^ l)) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (fun h' => by simp_all)
      · exact Or.inr (by omega)
    rw [Toolkit.zpow_add_one_of _ _ hD0, show l + -1 * 1 = l - 1 by ring, zpow_sub_one₀ ht0]
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t ^ l)) ^ k = Y
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t ^ l = Xr
    generalize t⁻¹ = xi
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Y * Lp * xi) * hd

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.Holds .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.Holds .complex :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.4 #18: splitting into two integrals. -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.conditions
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) (q + 1) = W2 at *
  generalize P.pow (d + e * P.pow t r) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : d + e * W5 = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz2 hz5
  grind

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 3.1.5 #17: splitting into two integrals. -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.conditions
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) (q + 1) = W2 at *
  generalize P.pow (d + e * P.pow t r) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : d + e * W5 = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz2 hz5
  grind

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents
