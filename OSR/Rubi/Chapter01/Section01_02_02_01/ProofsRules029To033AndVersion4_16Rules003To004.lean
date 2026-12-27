module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootsOfRealSum
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_02_01Rule030QuarticTrinomialPowerReduction with NeQ[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 7))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9095
  description := "rubi01_02_02_01Rule030QuarticTrinomialPowerReduction with NeQ[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `(x Qᵖ)' + 2 p (2 a + b x²) Qᵖ⁻¹ = (4 p + 1) Qᵖ` for `Q = a + b x² + c x⁴`,
so `∫ Qᵖ` reduces to `∫ (2 a + b x²) Qᵖ⁻¹` for an integer `p ≥ 1`. -/
theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.conditions rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.body
      rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.result rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction])
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, Defined, eval, hkp] at h
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hppos : 0 < p := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨(p - 1).toNat, by omega⟩
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((k : 𝕜) + 1 + -1) = some k := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((k : 𝕜) + 1 - 1) = some k := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hk0 : ¬ ((k : ℤ) < 0) := by omega
  have h4 : (4 * ((k : 𝕜) + 1) + 1) ≠ 0 := by
    have : (4 * ((k : 𝕜) + 1) + 1) = ((4 * k + 5 : ℕ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show 4 * k + 5 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hp, e1, e2, e3, e4, Toolkit.toInt_two I, Toolkit.toInt_four_eq_some I, Toolkit.toInt_neg_one I,
        I.toInt?_cast, hk0, hk1]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, Toolkit.toInt_four_eq_some I, hp,
        e1, e2, e3, e4, I.toInt?_cast, hk0, hk1]
      exact h4
  · simp only [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.integrals.map (·.1)) Φ "x" w)
        rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.result) = fun w =>
          w * (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ^ (k + 1) *
            (4 * ((k : 𝕜) + 1) + 1)⁻¹ +
          2 * ((k : 𝕜) + 1) * (4 * ((k : 𝕜) + 1) + 1)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, Toolkit.toInt_four_eq_some I, hp, e1, e2, e3, e4,
        I.toInt?_cast, z1]
      try ring_nf
      try simp
    rw [hfun]
    have hQd : HasDerivAt (fun w : 𝕜 => env "a" + env "b" * w ^ 2 + env "c" * w ^ 4)
        (env "b" * (2 * t) + env "c" * (4 * t ^ 3)) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_pow 4 t).const_mul (env "c"))
      convert this using 1 <;> first | rfl | (simp; ring) | ring
    have hP := hQd.pow (k + 1)
    simp only [Nat.add_sub_cancel] at hP
    refine ((((hasDerivAt_id' t).mul hP).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, eval, Toolkit.toInt_two I, Toolkit.toInt_four_eq_some I, hp, e1, e2, e3, e4, I.toInt?_cast, z1]
    have hI := mul_inv_cancel₀ h4
    linear_combination (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (k + 1) * hI

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.Holds .real :=
  rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.Holds .complex :=
  rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.1 #5** with `2 a (p + 1) (b² - 4 a c) ≠ 0`: the reduction of `(a + b x² + c x⁴)^p` for `p < -1`. -/
theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.body rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.body →
      (q < 0 → (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two, toInt_four_eq_some] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.toInt_two, toInt_four_eq_some]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
    first | (refine ⟨⟨fun h' => h (by omega), ?_⟩, ?_⟩ <;> simpa using hW) | (refine ⟨fun h' => h (by omega), ?_⟩; simpa using hW) | (refine ⟨fun h' => h (by omega), ?_, ?_⟩ <;> simpa using hW)
  · simp only [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" ^ 2 + -1 * 2 * env "a" * env "c" + 2 * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") +
        env "b" * env "c" * (4 * env "p" + 7) * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.body = (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q := by
      simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, eval, hkp, Toolkit.toInt_two, toInt_four_eq_some]
    set u := (2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu_def
    have hU : 2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * u = 1 := by
      rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.result) =
        fun w => (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c") * w - env "b" * env "c" * w ^ 3) * u *
          (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ^ (q + 1) + u * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) (2 * env "b" * t + 4 * env "c" * t ^ 3) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 4 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; ring)
    have hN : HasDerivAt (fun w => -(env "b" ^ 2 + -1 * 2 * env "a" * env "c") * w - env "b" * env "c" * w ^ 3)
        (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c") - 3 * env "b" * env "c" * t ^ 2) t := by
      have := ((hasDerivAt_id' t).const_mul (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c"))).sub ((hasDerivAt_pow 3 t).const_mul (env "b" * env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id])
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination Y * hU

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.Holds .real :=
  rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.Holds .complex :=
  rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.1 #3: rewriting as the same integral. -/
theorem rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated.body rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Version4_16Rule003QuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #5: raising a negative half-integer exponent of `a + b x^2 + c x^4`. -/
theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.body
      rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hD, -, -, ⟨ha, hp⟩, -⟩ := hcs
  have hQ0 := K.ne_zero _ _ hF.self_of_nhds
  have hQ := hF.mono fun x h => K.defined_add_one h
  refine ⟨hQ, fun Φ h1 => ⟨⟨hQ, Or.inl ⟨⟨ha, hp⟩, hD⟩⟩, ?_⟩⟩
  have d1 := K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hQ.self_of_nhds
    ((((hasDerivAt_pow 2 t).const_mul b).const_add a).add ((hasDerivAt_pow 4 t).const_mul c))
  have d2 : HasDerivAt (fun v => v * (b ^ 2 + -(2 * a * c) + b * c * v ^ 2))
      (b ^ 2 + -(2 * a * c) + 3 * b * c * t ^ 2) t :=
    ((hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_mul (b * c)).const_add _)).congr_deriv
      (by push_cast; ring)
  have ha0 := ha
  refine (((d2.mul d1).mul_const _).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [K.pow_add_one p hQ0]
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = U
  generalize hs : b ^ 2 + -(4 * a * c) = s at *
  generalize hz : a + b * t ^ 2 + c * t ^ 4 = z at *
  field_simp
  push_cast
  subst hs hz
  ring

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_01Rule029QuarticTrinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction) rfl []
    (by simp [rubi01_02_02_01Rule029QuarticTrinomialPowerReduction, rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction]) (by simp)
    rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule029QuarticTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction) rfl []
    (by simp [rubi01_02_02_01Rule029QuarticTrinomialPowerReduction, rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction]) (by simp)
    rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_02_01Rule030QuarticTrinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction, rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_01Rule030QuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction, rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction_holds_real : rubi01_02_02_01Rule030QuarticTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction, rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_02_01Rule030QuarticTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction, rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_01Rule030QuarticTrinomialPowerReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] (R : RootMulLawWhenSumIsReal I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting.body rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting.result rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hQ, hc0, -⟩ := hc
  obtain ⟨h1, h0⟩ := hF
  have hY := L.ne_zero_of_root_ne_zero h1 h0
  have hQ3 : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := hQ.elim (fun h => (L.root_of_pos _ h).1) fun h => h ▸ L.root_zero
  have hQ2 := L.root_sq _ hQ3
  have hQ1 : I.lt 0 (I.root (b ^ 2 + -1 * 4 * a * c) 2) ∨ I.root (b ^ 2 + -1 * 4 * a * c) 2 = 0 :=
    hQ.imp (L.root_lt _) fun h => pow_eq_zero_iff two_ne_zero |>.1 (hQ2.trans h)
  have hs : I.lt 0 (-1 * c) := by
    rw [neg_one_mul]
    exact L.lt_neg _ hc0
  have hS1 := L.root_lt _ hs
  have hS2 := L.root_sq _ (L.root_of_pos _ hs).1
  have hS3 := (L.root_of_pos _ hs).1
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = Q at *
  generalize I.root (-1 * c) 2 = S at *
  have h2S : I.lt 0 (2 * S) := L.lt_mul _ _ (L.lt_ofNat 2) hS1
  have h4 : (b + Q + 2 * c * x ^ 2) * (-1 * b + Q + -1 * 2 * c * x ^ 2) =
      2 * S * (2 * S) * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination hQ2 - 4 * (a + b * x ^ 2 + c * x ^ 4) * hS2
  have hE := L.lt_mul _ _ h2S h2S
  have hE0 := (L.root_of_pos _ hE).2
  have h5 := L.scale_mul _ _ 2⁻¹ (.inr hE) hE0 (L.root_pow _ 2⁻¹ h1 hY)
  have h6 := L.root_of_half _ _ 1 h5 (by norm_num [← two_mul])
  obtain ⟨-, h7⟩ := L.root_mul_eq_root_mul_root _ _ hE h6
  rw [L.root_mul_self h2S] at h7
  rw [← h4] at h6 h7
  have hs2 : b + Q + 2 * c * x ^ 2 + (-1 * b + Q + -1 * 2 * c * x ^ 2) = 2 * Q := by ring
  obtain ⟨h9, h10, h8⟩ := R.split (b + Q + 2 * c * x ^ 2) (-1 * b + Q + -1 * 2 * c * x ^ 2)
    (by rw [hs2]; exact hQ1.imp (L.lt_mul _ _ (L.lt_ofNat 2)) fun h => by rw [h, mul_zero]) h6
    (by rw [h7]; exact mul_ne_zero (L.root_of_pos _ h2S).2 h0)
  rw [h8] at h7
  have h11 := (L.root_of_pos _ h2S).2
  have h13 := (L.root_of_pos _ hS1).2
  have h12 := mul_ne_zero h11 h0
  rw [h7]
  exact ⟨⟨⟨⟨hQ3, h9⟩, hQ3, h10⟩, h12⟩, hS3, by field_simp⟩

theorem rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting_holds_real : rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting_holds_of_laws InterpretationLawsNearPoint.real RootMulLawWhenSumIsReal.real

theorem rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting_holds_complex : rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting_holds_of_laws InterpretationLawsNearPoint.complex RootMulLawWhenSumIsReal.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.conditions rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.body rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.result rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc0, hr, hq⟩ := hc
  have hs1 := L.root_sq _ hr
  generalize hqv : I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hf : (b * 2⁻¹ + -1 * q * 2⁻¹ + c * x ^ 2) * (b * 2⁻¹ + q * 2⁻¹ + c * x ^ 2) =
      c * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination -(4⁻¹ : 𝕜) * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hF)
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + b * x ^ 2 + c * x ^ 4 = c⁻¹ * ((b * 2⁻¹ + -1 * q * 2⁻¹ + c * x ^ 2) *
      (b * 2⁻¹ + q * 2⁻¹ + c * x ^ 2)) := by
    rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 hF hqv hr
  generalize e1 : b * 2⁻¹ + -1 * q * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize e2 : b * 2⁻¹ + q * 2⁻¹ + c * x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.conditions rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.body rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.result rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨⟨hc0, h1⟩, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * x ^ 2 + c * x ^ 4 = c * ((q + -1 * r * x + x ^ 2) * (q + r * x + x ^ 2)) := by
    linear_combination -e3 + x ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * c * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * x + x ^ 2 = D1 at *
  generalize e2 : q + r * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the absolute values only in the two new factor radicands. -/
def rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  description := "RUBI 1.2.2.1 #17, with absolute values" }

def rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = 1`, near `x = 2`. -/
theorem rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm, rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewriting] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2,
    show ∀ z : ℝ, z ^ (4 : ℝ) = z ^ (4 : ℕ) from fun z => Real.rpow_natCast z 4] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  refine ⟨(√|a|)⁻¹, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by first | assumption | (apply right_ne_zero_of_mul; assumption)
  have hT := Real.sqrt_ne_zero'.1 hR
  obtain ⟨p1, p2, hK⟩ := sqrt_abs_mul_sqrt_abs_mul_inv_sqrt_of_pos (fac x) hT
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have p1 := p1.le
  have p2 := p2.le
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · rw [← hK]
    have e : √|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹| * (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ * (√|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹|)⁻¹ = (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ := by
      rw [mul_comm _ (√(a + b * x ^ 2 + c * x ^ 4))⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero r1 r2), mul_one]
    simp only [mul_inv] at e ⊢
    linear_combination (1) * e

/-- Keep the printed formula and avoid the cuts of the two new radicands. -/
def rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))]
  description := "Even quartic square-root factorization away from the two new cuts" }

def rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `c = -1`, near `x = 1/2`. -/
theorem rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have K := L.pow
  have p4 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 4 = z ^ 4 := by simpa using K.pow_int z 4
  have hF := hF.self_of_nhds
  simp only [rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts, rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [K.pow_neg_one, K.pow_two, p4, rootD] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨a0, c0, _, hD⟩ := hc
  have hq := L.root_sq _ ((rootD _).2 hD)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  casesm* _ ∧ _
  have hR : I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by first | assumption | exact right_ne_zero_of_mul (by assumption)
  have hW : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := (rootD _).2 (by assumption)
  have w0 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := fun z => hR ((pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hW).trans z))
  refine ⟨⟨⟨.of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n1 (mul_ne_zero two_ne_zero c0)⟩,
    .of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n2 (mul_ne_zero two_ne_zero c0)⟩, fun ⟨s1, s2⟩ => ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  have hU : I.rootDefined (1 + 2 * c * t ^ 2 * (b + -1 * q)⁻¹) 2 := (rootD _).2 (.inl s1)
  have hV : I.rootDefined (1 + 2 * c * t ^ 2 * (b + q)⁻¹) 2 := (rootD _).2 (.inl s2)
  have r1 := (L.root_sq_eq_and_root_ne_zero ⟨hU, Complex.slitPlane_ne_zero s1⟩).2.2.2
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨hV, Complex.slitPlane_ne_zero s2⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_root_product_div_root_eq_zero a0
    (hasDerivAt_quartic_unit_factor c _ t) (hasDerivAt_quartic_unit_factor c _ t)
    (hasDerivAt_even_quartic a b c t) hU hV hW w0 fac, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · have hcancel (A B W : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) : A * B * W⁻¹ * (A * B)⁻¹ = W⁻¹ := by
      rw [mul_comm _ W⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hA hB), mul_one]
    have heq := congrArg (fun z : ℂ => (1) * z) (hcancel _ _ (I.root (a + b * t ^ 2 + c * t ^ 4) 2) r1 r2)
    simp only [mul_inv] at heq ⊢
    linear_combination heq

end

end OSR.Rubi
