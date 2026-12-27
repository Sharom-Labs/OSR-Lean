module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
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

/-- rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction with NeQ[Multiply[a, b, e, Add[m, 1]], 0]; NeQ[b, 0] (numerically checked) -/
def rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9046
  description := "rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction with NeQ[Multiply[a, b, e, Add[m, 1]], 0]; NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.4 #17** with `a b e (m + 1) ≠ 0` and `b ≠ 0`. -/
theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "a" * env "b" * env "e" * (env "m" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h2 : env "m" + env "n" * (env "p" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body →
      (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, hkm, hkn, hkp1]
    exact ⟨h1', h2', fun h => h3' (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    exact ⟨⟨⟨fun h => h1' (by omega), h2', fun h => h3' (by omega)⟩,
      ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hW1)),
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hW1))⟩,
        right_ne_zero_of_mul (left_ne_zero_of_mul hW1)⟩, right_ne_zero_of_mul hW1⟩, hb⟩
  · simp only [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkm, hkn, hkp1]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body =
        (env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, hkm, hkn, hkp]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result) =
        fun w => (env "b" * env "c" + -1 * env "a" * env "d") * (env "e" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a" * env "b" * env "e" * (env "m" + 1))⁻¹ +
          env "d" * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hct : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hct0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.2.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "b" * env "c" + -1 * env "a" * env "d")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct0, Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "e" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ j) ^ q = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    simp only [hm, hn, hp] at hW1 h2 ⊢
    set u1 := (env "a" * env "b" * env "e" * ((k : 𝕜) + 1))⁻¹ with hu1_def
    set u2 := (env "b")⁻¹ with hu2_def
    have hU1 : env "a" * env "b" * env "e" * ((k : 𝕜) + 1) * u1 = 1 := by
      rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "b" * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hb
    have hrel : env "a" * env "e" * ((k : 𝕜) + 1) * u1 = u2 := by
      have h0 : env "b" * (env "a" * env "e" * ((k : 𝕜) + 1) * u1 - u2) = 0 := by
        linear_combination hU1 - hU2
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hb
      · linear_combination h
    push_cast
    linear_combination (C * Y * (env "c" + env "d" * T)) * hU2 +
      ((env "b" * env "c" + -1 * env "a" * env "d") * u1 * env "e" * C * Y * ((q : 𝕜) + 1) * env "b") * key +
      ((env "b" * env "c" + -1 * env "a" * env "d") * u1 * env "e" * C * Y * env "b" * T) * h2 + ((env "b" * env "c" + -1 * env "a" * env "d") * C * Y) * hrel

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .real :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #17: raising the exponent of `a + b x^n`, when `m + n (p + 1) + 1 = 0`. -/
theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨⟨⟨ha, hb⟩, -⟩, hm⟩, -⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul
      ((b * c + -(a * d)) * (a * b * e * (m + 1))⁻¹)).add
    (h1.const_mul (d * b⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (-X * U * b * y * (b * c + -(a * d))) * hrel

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_complex_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_complex : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_real : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction_holds_real_integer_exponents : rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction, rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule012XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents
