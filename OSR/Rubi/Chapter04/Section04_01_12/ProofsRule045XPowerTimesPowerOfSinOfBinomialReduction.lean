module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked) -/
def rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9051
  description := "rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#43"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.12 #43** with `m = 2 n - 1`, `p > 1` and `b n p ≠ 0`: the reduction of
`x^m sin(a + b xⁿ)^p`. -/
theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.result rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "b" * env "n" * env "p" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  obtain ⟨⟨hb, hn⟩, hp0⟩ := hW1'
  have hmeq : env "m" + -1 * 2 * env "n" + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    push_cast at h
    linear_combination h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hkj : k = 2 * j - 1 := by
    have h1 : I.toInt? (env "m") = some (2 * j - 1) :=
      (I.toInt?_eq _ _).2 (by push_cast; rw [← h_n]; linear_combination hmeq)
    rw [hk_m] at h1
    exact Option.some.inj h1
  have hj0 : j ≠ 0 := by
    intro h; apply hn; rw [h_n, h]; simp
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hq0, hq2] at hw ⊢
    first | exact hw | exact ⟨hw.1, hw.2.1⟩ | exact ⟨hw.1, hw.2⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hq0, hq1, hb, hn, hp0] at hw ⊢
    first | exact hw.2 | exact ⟨hw.2, hw.2⟩ | exact ⟨hw.2, hw.2, hw.2⟩
  · simp only [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hD0 := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, hq0] at hD0
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (by first | exact hD0.2 h | exact hD0 h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body = t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set P := (env "p")⁻¹ with hP_def
    have hU2 : env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2 * W2 = 1 := by
      rw [hW2_def]; exact mul_inv_cancel₀ (by simp [hb, hn, hp0])
    have hU1 : env "b" * env "n" * env "p" * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hUp : env "p" * P = 1 := by rw [hP_def]; exact mul_inv_cancel₀ hp0
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.result) =
        fun w => env "n" * I.sin (env "a" + env "b" * w ^ j) ^ q * W2 + -1 * w ^ j * I.cos (env "a" + env "b" * w ^ j) * I.sin (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * P * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hP_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    have hMd := HasDerivAt.comp t (hs _) hin
    have hNd := HasDerivAt.comp t (hcs _) hin
    have hX := hasDerivAt_zpow j t hx
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((hMq.const_mul (env "n")).mul_const W2).add ((((hX.const_mul (-1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul ((env "p" + -1) * P))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply]
    have hTk : t ^ k = t ^ j * t ^ (j - 1) := by
      rw [hkj, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring
    have hM0 : I.sin (env "a" + env "b" * t ^ j) ^ q = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : I.sin (env "a" + env "b" * t ^ j) ^ (q - 1) = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hTk, hM0, hM1]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) = R
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (j - 1) = T1
    generalize t ^ j = Tn
    clear_value W2 W1 P
    simp only [h_n, h_p] at hU2 hU1 hUp ⊢
    push_cast
    linear_combination (S * C * R * T1 * (j : 𝕜) * W1) * hU2 + (-C ^ 2 * R * T1 * Tn - S * C * R * T1 * env "b" * (j : 𝕜) ^ 2 * (q : 𝕜) * W2 + R * T1 * Tn * P) * hU1 + (R * T1 * Tn - R * T1 * Tn * env "b" * (j : 𝕜) * W1) * hUp + (R * T1 * Tn * (W1 * env "b" * (j : 𝕜) - 1)) * hpt

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.Holds .real :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.Holds .complex :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #43: lowering `p` by 2. -/
theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions
      rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.result
      rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_complex : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_real : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real_integer_exponents
