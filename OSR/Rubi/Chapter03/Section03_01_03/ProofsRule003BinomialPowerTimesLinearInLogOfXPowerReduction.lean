module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" then 1 else if s="r" then -1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[d, 0] (numerically checked) -/
def rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "n", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9089
  description := "rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:1" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#1"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.sampleAssignment "x" w) rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate rfl rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate] at hi
    subst i
    rfl

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

theorem Section03_01_03.complex_zpow_add_one (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem Section03_01_03.mul_div_cancel_of_monomial_ne_zero (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp

def rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase : CalculusRule := { rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate with
  id := rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions ++ [Toolkit.constantLogTerm] }

theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.conditions rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env guards t hF
  have hc : ∀ g ∈ rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex env := fun g hg => guards g (by simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase, hg])
  have guard := guards Toolkit.constantLogTerm (by simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase])
  simp [Toolkit.constantLogTerm,Condition.Holds,Defined,eval,FieldInterpretation.complex] at guard
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq, hkr, hkn] at h
  have hq : env "q" = (l : ℂ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℂ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (r : ℂ) * ((l : ℂ) + 1) + 1 = 0 := by rw [← hr, ← hq]; exact hrel0
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body →
      ((r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ env "c" * w ^ j ≠ 0 := by
    intro w h
    simpa [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq, hkr, hkn] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkr, e2]
    exact ⟨h1, fun h => h2 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD w hw
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, e2, hkr, hkn, hm1]
    grind
  · simp only [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkr, e2]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body =
        (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Complex.log (env "c" * t ^ j)) := by
      simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkq, hkr, hkn]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => w * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Complex.log (env "c" * w ^ j)) * (env "d")⁻¹ +
          -1 * env "b" * env "n" * (env "d")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.complex, assignmentWithIntegralValues, e2, hkr, hkn, hm1]
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : env "d" + env "e" * t ^ r ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : env "d" + env "e" * t ^ r ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℂ) * t ^ (r - 1) * t = (r : ℂ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Section03_01_03.complex_zpow_add_one _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Complex.log (env "c" * w ^ j)) (env "b" * ((j : ℂ) / t)) t :=
      by
        rcases guard with hb | hz
        · simpa [hb] using hasDerivAt_const t (env "a")
        · have hj : j = 0 := by exact_mod_cast (hz.symm.trans hn).symm
          simpa [hj] using hasDerivAt_const t (env "a" + env "b"*Complex.log (env "c"))
    have hin : HasDerivAt (fun w => env "d" + env "e" * w ^ r) (env "e" * ((r : ℂ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine (((((hasDerivAt_id' t).mul hDd).mul hd1).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply, id]
    rw [Section03_01_03.complex_zpow_add_one _ _ hDz0]
    have htX := Section03_01_03.mul_div_cancel_of_monomial_ne_zero _ t j hc0
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Complex.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℂ) / t = X at htX ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    simp only [hq, hn]
    push_cast
    linear_combination V * ((env "a" + env "b" * Lg) * hdd + ((env "a" + env "b" * Lg) * di * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * ((l : ℂ) + 1) * env "e" * di) * key + ((env "d" + env "e" * Tr) * env "b" * di) * htX)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.3 #1** with `d ≠ 0` and `r (q + 1) + 1 = 0`, over ℝ: integration by parts, from
`(d + e xʳ) + r (q + 1) e xʳ = d` and `x (n/x) = n`. -/
theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkr, hkn] at h
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (r : ℝ) * ((l : ℝ) + 1) + 1 = 0 := by rw [← hr, ← hq]; exact hrel0
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body →
      ((r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simpa [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkr, hkn] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkr, e2]
    exact ⟨h1, fun h => h2 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD w hw
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e2, hkr, hkn, hm1]
    first
      | exact ⟨⟨⟨h1, fun h => h2 (by omega)⟩, h3, h4⟩, hd0⟩
      | exact ⟨⟨h1, fun h => h2 (by omega)⟩, ⟨h3, h4⟩, hd0⟩
  · simp only [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkr, e2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body =
        (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkq, hkr, hkn]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => w * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * (env "d")⁻¹ +
          -1 * env "b" * env "n" * (env "d")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e2, hkr, hkn, hm1]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : env "d" + env "e" * t ^ r ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : env "d" + env "e" * t ^ r ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℝ) * t ^ (r - 1) * t = (r : ℝ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ j)) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hin : HasDerivAt (fun w => env "d" + env "e" * w ^ r) (env "e" * ((r : ℝ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine (((((hasDerivAt_id' t).mul hDd).mul hd1).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply, id]
    rw [Toolkit.zpow_add_one_of _ _ hDz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    simp only [hq, hn]
    push_cast
    linear_combination V * ((env "a" + env "b" * Lg) * hdd + ((env "a" + env "b" * Lg) * di * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * ((l : ℝ) + 1) * env "e" * di) * key + ((env "d" + env "e" * Tr) * env "b" * di) * htX)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.conditions rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.body rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.result rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals from rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.3 #1: raising `q` by 1. -/
theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t r = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz2 : d + e * W3 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.3 #1: raising `q` by 1. -/
theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.conditions
      rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.body rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.result
      rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase, rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "n" = n, env "q" = q, env
    "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t r = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz2 : d + e * W3 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase_holds_real : rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase.HoldsForAllExponents .real :=
  rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerateConstantLogCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
