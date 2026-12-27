module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.HalfPower
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction with NeQ[Multiply[e, Add[Multiply[n, Add[q, 2]], 1]], 0] (numerically checked) -/
def rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "c", "d", "e", "n", "q", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int 0)]
  priority := 9035
  description := "rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction with NeQ[Multiply[e, Add[Multiply[n, Add[q, 2]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#20"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.3 #20** with `e (n (q + 2) + 1) ≠ 0`. -/
theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "e" * (env "n" * (env "q" + 2) + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm, hkn] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkm1 : I.toInt? (env "q" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn, hkn2, hkm] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkm]
    exact ⟨⟨h1', h2'⟩, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkn1, hkn, hkm1, Toolkit.toInt_neg_one]
    exact ⟨⟨fun h => h1' (by omega), h1', fun h => h2' (by omega)⟩,
      left_ne_zero_of_mul hW, right_ne_zero_of_mul hW⟩
  · simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    set u := (env "e" * (env "n" * (env "q" + 2) + 1))⁻¹ with hu_def
    have hU : env "e" * (env "n" * (env "q" + 2) + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ j) ^ k *
        (env "a" * env "e" * (env "n" * (env "q" + 2) + 1) + -1 * env "c" * env "d" * (env "n" + 1) * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hkn, hkm]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body =
        (env "d" + env "e" * t ^ j) ^ k * (env "a" + env "c" * t ^ (2 * j)) := by
      simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, eval, hkn, hkn2, hkm]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.result) =
        fun w => env "c" * w ^ (j + 1) * (env "d" + env "e" * w ^ j) ^ (k + 1) * u + u * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkn1, hkn, hkm1, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hv : (env "d" + env "e" * t ^ j) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hv0 : (env "d" + env "e" * t ^ j) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "d" + env "e" * w ^ j) (env "e" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "e")).const_add (env "d")
    refine (((((hasDerivAt_zpow (j + 1) t hx1).const_mul (env "c")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (k + 1) _ hv) hin)).mul_const u).add (hΦ'.const_mul u)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hx, Toolkit.zpow_add_one_of _ _ hv0,
      show t ^ (2 * j) = (t ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
    generalize (env "d" + env "e" * t ^ j) ^ k = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    clear_value u
    simp only [hn, hm] at hU ⊢
    push_cast
    linear_combination (Y * (env "a" + env "c" * T ^ 2)) * hU +
      (env "c" * u * T * ((k : 𝕜) + 1) * Y * env "e") * key

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.Holds .real :=
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.Holds .complex :=
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #20: the term in `x^(2 n)` is integrated by parts, `b = 0`. -/
theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, he, hs⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  have hNi := hN.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_pow_div hNi.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => d + e * P.pow v n) hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (c * (e * (n * (q + 2) + 1))⁻¹)).add (hΦ.const_mul ((e * (n * (q + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(double_and_negative_power_values K combine hn1).2.2.1, K.pow_add_one q hD0, K.pow_add_one n ht]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule017BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule017BinomialOverBinomialExpansion.body rubi01_02_03_03Rule017BinomialOverBinomialExpansion.result rubi01_02_03_03Rule017BinomialOverBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule017BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx (by tauto)
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h1 : I.rootDefined (2 * d * e) 2 := by tauto
  have hl : c ≠ 0 := by tauto
  have ho : e ≠ 0 := by tauto
  have he : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (2 * d * e) 2 = r at *
  have hf : e ^ 2 * (a + c * (X ^ 2) ^ 2) = c * ((d + r * X + e * X ^ 2) * (d + -1 * r * X + e * X ^ 2)) := by
    linear_combination -he + c * X ^ 2 * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1
    (right_ne_zero_of_mul (hf ▸ mul_ne_zero (pow_ne_zero 2 ho) hT))
  have h2l := mul_ne_zero two_ne_zero hl
  refine ⟨by tauto, by tauto, ?_⟩
  have hv' : a + c * (X ^ 2) ^ 2 = c * ((d + r * X + e * X ^ 2) * (d + -1 * r * X + e * X ^ 2)) * (e ^ 2)⁻¹ := by
    rw [← hf]; field_simp
  rw [hv']
  clear hf hv' hs1 h1 he hT h2l
  clear hc hv hF
  generalize e1 : d + r * X + e * X ^ 2 = D1 at *
  generalize e2 : d + -1 * r * X + e * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule017BinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule017BinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

end OSR.Rubi
