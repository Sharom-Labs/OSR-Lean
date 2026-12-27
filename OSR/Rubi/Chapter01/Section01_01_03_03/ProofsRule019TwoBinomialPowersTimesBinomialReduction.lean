module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  independent := ["a1", "b1", "a2", "b2", "c", "d", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)]
  priority := 9108
  description := "rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #16** with `a2 b1 + a1 b2 = 0` and `b1 b2 (n (p + 1) + 1) ≠ 0`:
`(a1 + b1 x^(n/2))(a2 + b2 x^(n/2)) = a1 a2 + b1 b2 xⁿ`. -/
theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hn2 : env "non2" = env "n" * 2⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_neg_one] using h
  have hab : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : (env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkh : I.toInt? (env "non2") with _ | h
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh, hkp] at h
  rcases hkn : I.toInt? (env "n") with _ | nn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh, hkp, hkn] at h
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
  have h2ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body →
      ((h < 0 → ¬w = 0) ∧ (q < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0)) ∧ (q < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0) := by
    intro w hd
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh, hkp, hkn] at hd
    exact ⟨hd.1.1, hd.1.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hBody w hw
    simp [Defined, eval, hkp, eh, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨h1, h2⟩, h1, h3⟩ | exact ⟨⟨h1, h2⟩, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hBody w hw
    have g2 : q + 1 < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0 := fun hh => h2 (by omega)
    have g3 : q + 1 < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0 := fun hh => h3 (by omega)
    have hW' := hW
    simp only [ne_eq, mul_eq_zero, not_or] at hW'
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp, eh, e1, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨⟨h1, g2⟩, h1, g3⟩, hW'⟩ | exact ⟨⟨⟨⟨h1, g2⟩, h1, g3⟩, hW'⟩, hW'⟩
  · simp only [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hT, hA⟩, hB⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ h := by
      by_cases hh : h < 0
      · exact Or.inl (hT hh)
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
    have hΦ' : HasDerivAt (Φ "I1") ((env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkp, eh, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body = (env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q * (env "c" + env "d" * (t ^ h) ^ 2) := by
      simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, hkh, hkp, hkn]
      rw [show (2 * h) = h * 2 by ring, zpow_mul]
      norm_cast
      try simp
    set W := ((env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)))⁻¹ with hW_def
    have hWW : (env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) =
        fun w => env "d" * w * (env "a1" + env "b1" * w ^ h) ^ (q + 1) * (env "a2" + env "b2" * w ^ h) ^ (q + 1) * W + (-1 * (env "a1" * env "a2" * env "d" + -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1))) * W * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hkp, eh, e1, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow h t hx
    have hU1d : HasDerivAt (fun w => (env "a1" + env "b1" * w ^ h)) (env "b1" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU2d : HasDerivAt (fun w => (env "a2" + env "b2" * w ^ h)) (env "b2" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU1p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hU1d
    have hU2p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB1) hU2d
    have hX : HasDerivAt (fun w => env "d" * w) (env "d" * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hU1p).mul hU2p).mul_const W).add (hΦ'.const_mul ((-1 * (env "a1" * env "a2" * env "d" + -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1))) * W))).congr_deriv ?_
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
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "a1" + env "b1" * t ^ h) ^ q = U1q
    generalize (env "a2" + env "b2" * t ^ h) ^ q = U2q
    generalize t ^ (h - 1) = T1 at k1 ⊢
    generalize t ^ h = Y at k1 ⊢
    clear_value W
    simp only [h_n, h_p] at hWW ⊢
    push_cast
    linear_combination (U1q * U2q * W * env "d" * ((q : 𝕜) + 1) * (2 * Y * env "b1" * env "b2" + env "a1" * env "b2" + env "a2" * env "b1")) * k1 +
      (U1q * U2q * W * Y * env "d" * ((h : 𝕜) * (q : 𝕜) + (h : 𝕜) + 1)) * hab + (U1q * U2q * (Y ^ 2 * env "d" + env "c")) * hWW

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .real := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .complex := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #16: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`. -/
theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions
      rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body
      rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, -, ⟨hb1, hb2⟩, hs⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (d * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹)).add (hΦ.const_mul
    ((b1 * b2 * c * (2 * N * (p + 1) + 1) + -(a1 * a2 * d)) * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  generalize hs' : 2 * N * (p + 1) + 1 = s at hs ⊢
  field_simp
  rw [← hzD, ← hzF, ← hs']
  linear_combination (-U * V * d * y * (1 + (p + 1) * N)) * h1

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_complex_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_complex : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_real : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_real_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents
