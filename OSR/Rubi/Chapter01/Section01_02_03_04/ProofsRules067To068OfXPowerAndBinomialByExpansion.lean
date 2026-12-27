module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.Lemmas.ProvenanceOfExpansions
public import OSR.Toolkit.LinearCombination
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.IntegerPowers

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

/-- rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansion with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, n]], 0] -/
def rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "p") (.int 0), .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.var "d") (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.int 0)]
  priority := 9231
  description := "rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansion with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, n]], 0]"
  provenance := Section01_02_03_04.provenanceFromIntegrationRulesAndRubiInSection01020304 "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:64" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#64"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate])
  have gp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate])
  have gm := hc (.gt (.int 0) (.var "m")) (by simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hk : k < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; simp only [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa using gm)
  have hA0 := hc (.ne (.app2 .mul (.var "d") (.var "e")) (.int 0)) (by simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.int 0)) (by simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, hk_n, Toolkit.toInt_two] at hA1
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have emn : I.toInt? (env "m" + env "n") = some (k + j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emn2 : I.toInt? (env "m" + 2 * env "n") = some (k + 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk0 : k < 0 := by omega
  have hf0 : env "f" ≠ 0 := by
    intro h; simp [h, e2', zero_zpow _ (show (j : ℤ) ≠ 0 by omega)] at hA1
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.body → (env "f" * w) ≠ 0 ∧ (env "d" + env "e" * w ^ j) ≠ 0 := by
    intro w h
    simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_m, hk_p, hk_n, e2, hsq, hj0, hj2, hq0, Toolkit.toInt_neg_one] at h
    first | exact ⟨mul_ne_zero (h.1.1 hk0).1 (h.1.1 hk0).2, h.2⟩ | exact ⟨mul_ne_zero (h.1 hk0).1 (h.1 hk0).2, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, e2', hsq, ep1, ep1', emn, emn2, hj0, hj2, hq1, Toolkit.toInt_neg_one, left_ne_zero_of_mul h1, right_ne_zero_of_mul h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_n, e2', Toolkit.toInt_neg_one, Toolkit.toInt_two, hA0, hA1, hf0, zpow_ne_zero _ hf0]
  · simp only [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hE0, hD0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "e" + env "c" * env "d" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, e2', hsq, ep1, ep1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "d" + env "e" * t ^ j)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, e2', hsq, ep1, ep1', emn, emn2, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "c" * (t ^ j) ^ 2) ^ q * (env "d" + env "e" * t ^ j)⁻¹ := by
      simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, eval, hk_m, hk_n, hk_p, e2, hsq, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.result) =
        fun w => 1 * (env "d" * env "e")⁻¹ * Φ "I1" w + -1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * (env "d" * env "e" * env "f" ^ j)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, hk_n, e2', Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [zpow_add₀ hE0 k (j), show (env "a" + env "c" * (t ^ j) ^ 2) ^ q = (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "a" + env "c" * (t ^ j) ^ 2) by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "f" * t) ^ k = Ek
    rw [mul_zpow (env "f") t (j)]
    
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1) = Qp
    generalize env "f" ^ j = Fj at hA1 ⊢
    generalize t ^ j = Y at hD0 ⊢
    casesm* _ ∧ _
    field_simp
    ring

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.Holds .real := rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.Holds .complex := rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #64: one division step by `d + e x^n`, `b = 0`. -/
theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.body
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, ⟨hd, he⟩, -, -⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN2, hQ⟩, hN, hE⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXi hQi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add
    (h2.const_mul ((-(a * e ^ 2) + -(c * d ^ 2)) * (d * e * f ^ N)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow N hX0 (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.3.4 #63, with d ≠ 0. -/
def rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11988
  description := "RUBI 1.2.3.4 #63"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:63" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#63"

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp4 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H12 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := p + -1
      * 1) (r := P.pow (a + b * x ^ k1 + c * (x ^ k1) ^ 2) p * (a + b * x ^ k1 + c
      * (x ^ k1) ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨H7, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp5.1⟩, ⟨hp4.1, ⟨hp1.1, hp2.1⟩, hp5.1⟩, hp1.1, H12⟩,
      ⟨mul_ne_zero (H6) (H5), hp3.1, mul_ne_zero (mul_ne_zero (H6) (H5)) ((zpow_ne_zero k1 H2))⟩,
      ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : a + b * x ^ k1 + c * (x ^ k1) ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + b * X2 + c * X2 ^ 2) p = X4 at *
  generalize eD1 : a + b * X2 + c * X2 ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
