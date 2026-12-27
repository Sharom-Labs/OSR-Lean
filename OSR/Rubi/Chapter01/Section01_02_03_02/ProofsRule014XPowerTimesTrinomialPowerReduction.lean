module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_02.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction with NeQ[Multiply[d, Add[m, Multiply[2, n, p], 1]], 0] -/
def rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "p"), .gt (.var "p") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0)]
  priority := 9221
  description := "rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction with NeQ[Multiply[d, Add[m, Multiply[2, n, p], 1]], 0]"
  provenance := Section01_02_03_02.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:10" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.conditions rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.body rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ej21 : I.toInt? (2 * env "n" + -1 * 1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej21' : I.toInt? (2 * env "n" + -1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ek2 : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek2' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21 : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hY := hasDerivAt_zpow j t (Or.inr (by omega))
  have hQd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2)) (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
    ((hY.const_mul (env "b")).const_add (env "a")).add ((hY.pow 2).const_mul (env "c"))
  have rtj : t ^ j = t ^ (j - 1) * t := by
    rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have gp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate])
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hA0 := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hK0 := hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hK0
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.body → (k < 0 → (env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', hj0, hj2, hq0] at h
    first | exact fun hk => mul_ne_zero (h hk).1 (h hk).2 | exact fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', hj0, hj2, hq1]
    first | done | exact fun hk => ⟨left_ne_zero_of_mul (h1 hk), right_ne_zero_of_mul (h1 hk)⟩
  · filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', hj0, hj2, hq0, hA0, hK0]
    first | done | exact fun hk => right_ne_zero_of_mul (h1 (by omega)) | exact fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩
  · simp only [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE' := hBody t hF.self_of_nhds
    have hE0 : (env "d" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE' h)
      · exact Or.inr (by omega)
    have hE1 : (env "d" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ k * (2 * env "a" + env "b" * t ^ j) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1']
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1']
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ^ q * (env "d" * (env "m" + 2 * env "n" * env "p" + 1))⁻¹ +
          env "n" * env "p" * (env "m" + 2 * env "n" * env "p" + 1)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) ((hasDerivAt_id' t).const_mul (env "d"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hQd
    refine (((hEp.mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hE0, show (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q = (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "d" * t) ^ k = Ek
    generalize (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1) = Qp
    rw [rtj]
    generalize t ^ (j - 1) = T1
    simp only [h_m, h_n, h_p] at *
    casesm* _ ∧ _
    generalize hKe : (k : 𝕜) + 2 * (j : 𝕜) * (q : 𝕜) + 1 = K at *
    field_simp
    rw [← hKe]
    push_cast
    ring

theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.Holds .real := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.Holds .complex := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction
  _root_.OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.2 #10: lowering the exponent of the trinomial. -/
theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.body
      rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, -, -, hs, hdd, -⟩ := hcs
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX, hN⟩, ⟨hN, hN2⟩, hT.mono fun x h => K.defined_add_neg_one h⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, ⟨hN, hN2⟩, hT⟩, Or.inl ⟨hdd, hs⟩⟩, Or.inl hs⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul (Toolkit.hasDerivAt_pow_trinomial K hN0
    hN2.self_of_nhds hT.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : m + 2 * n * p + 1 = s at *
  field_simp
  subst hz hr
  ring

theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h3 := h (.int (.var "p")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h3 := h (.int (.var "p")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction_holds_real : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h3 := h (.int (.var "p")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h3 := h (.int (.var "p")) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents
