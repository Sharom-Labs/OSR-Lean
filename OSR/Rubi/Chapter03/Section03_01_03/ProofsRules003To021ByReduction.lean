module

public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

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
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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
    first | exact ⟨h1, fun h => h2 (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD w hw
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e2, hkr, hkn, hm1]
    first
      | exact ⟨⟨⟨h1, fun h => h2 (by omega)⟩, h3, h4⟩, hd0⟩
      | exact ⟨⟨h1, fun h => h2 (by omega)⟩, ⟨h3, h4⟩, hd0⟩
      | (trace_state; sorry)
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked) -/
def rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "q")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9017
  description := "rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:7" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#7"

/-- rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction with NeQ[d, 0] (numerically checked) -/
def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9028
  description := "rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:5" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#5"

/-- rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "n", "q"]
  conditions := [.gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9103
  description := "rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:10" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- complex: counterexample at the branch cut of the principal logarithm: at d = q = b = c = n = 1 and the other metavariables 0 the integrand log x is defined near x = -1, but the result contains x log x/3 and jumps across the cut (Lean theorem quadPowLog_counterexample_complex). -/
theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "d" ∨ s = "q" ∨ s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "d" ∨ s = "q" ∨ s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "d" ∨ s = "q" ∨ s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * l * (2 + 1)⁻¹) w (Complex.log w) + (fun w => -((2 + 1)⁻¹ * Φ "I1" w) + 2 * (2 + 1)⁻¹ * Φ "I2" w) w := by
      funext w
      simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * l * (2 + 1)⁻¹) (by fun_prop) (by
      intro h
      apply mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
      linear_combination (-3 / 2 : ℂ) * h)
      (fun w => -((2 + 1)⁻¹ * Φ "I1" w) + 2 * (2 + 1)⁻¹ * Φ "I2" w) (by simp only [hΦd]; fun_prop)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Integration by parts for `(d + e x²)^q (a + b log(c xⁿ))`, `q ≥ 1`, over ℝ. -/
theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction])
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  have hq : 0 < q := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq] at hgq; exact_mod_cast hgq
  have hq1 : intValue? (env "q" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq]; push_cast; ring)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hq1n : ¬ q - 1 < 0 := by omega
  have hqn : ¬ q < 0 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h2q : (2 : ℝ) * q + 1 ≠ 0 := (by linarith : (0 : ℝ) < 2 * q + 1).ne'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkq, hqn, h2] at h
    exact h
  have h2q' : 2 * env "q" + 1 ≠ 0 := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq]; exact h2q
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨h1, h1'⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, hkq, hq1, hqn, hq1n, h2]
      try exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkq, hqn, h2, hm1, h2q']
    try exact ⟨h1, h1'⟩
  · simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set Q : ℝ → ℝ := fun w => env "d" + env "e" * w ^ 2 with hQdef
    set L : ℝ → ℝ := fun w => env "a" + env "b" * Real.log (env "c" * w ^ n) with hLdef
    have hQ : HasDerivAt Q (env "e" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul _).const_add _
    have hQq : HasDerivAt (fun w => Q w ^ q) ((q : ℝ) * Q t ^ (q - 1) *
        (env "e" * ((2 : ℕ) * t ^ (2 - 1)))) t :=
      (hasDerivAt_zpow q (Q t) (Or.inr hq.le)).comp t hQ
    have hL : HasDerivAt L (env "b" * ((n : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _
    have key := (((((hasDerivAt_id t).mul hQq).mul hL).mul_const (2 * env "q" + 1)⁻¹).add
      (hΦ1.const_mul (-1 * env "b" * env "n" * (2 * env "q" + 1)⁻¹))).add
      (hΦ2.const_mul (2 * env "d" * env "q" * (2 * env "q" + 1)⁻¹))
    convert key using 1
    · funext w
      simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkq, h2, hm1, hQdef, hLdef]
    · simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkq, hq1, h2, hm1, hQdef, hLdef]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have hI := mul_inv_cancel₀ h2q
      simp only [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkq]
      generalize (2 * (q : ℝ) + 1)⁻¹ = J at hI ⊢
      generalize env "a" + env "b" * Real.log (env "c" * t ^ n) = B
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = (j : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
      rw [add_sub_cancel_right, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, zpow_natCast] at *
      push_cast at hI ⊢
      linear_combination (-((env "d" + env "e" * t ^ 2) ^ (j + 1) * B)) * hI +
        (-(env "b" * (env "d" + env "e" * t ^ 2) ^ (j + 1) * J)) * e1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction** with `d ≠ 0` and `p > 0`, over ℝ:
`d/dx [x / (d (d + e x))] = 1/(d + e x)²` and `x (n/x) = n`. -/
theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate_holds_real_integer_exponents : rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.conditions rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.body
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.result rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate])
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hg
    rw [hp] at hg; exact_mod_cast hg
  have e1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have e1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.body →
      ((j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j) ∧ env "d" + env "e" * w ≠ 0 := by
    intro w h
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, h2, hm1] at h
    first | exact ⟨h.1.1, h.2⟩ | exact ⟨h.1, h.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', hm1]
    first | exact ⟨⟨h1, fun h => absurd h (by omega)⟩, h2'⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkn, hm1]
    first | exact ⟨⟨⟨h1, fun h => absurd h (by omega)⟩, hd0, h2'⟩, hd0⟩ | exact ⟨⟨h1, fun h => absurd h (by omega)⟩, hd0, h2'⟩
  · simp only [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨-, hc0⟩, hD0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.body =
        (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q * ((env "d" + env "e" * t) ^ 2)⁻¹ := by
      simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, eval, FieldInterpretation.real, hkp, hkn, h2, hm1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ q * (env "d" * (env "d" + env "e" * w))⁻¹ +
          -1 * env "b" * env "n" * env "p" * (env "d")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkn, hm1]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ j)) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hP := (hasDerivAt_zpow q _ (Or.inr hq.le)).comp t hd1
    have hC : HasDerivAt (fun w => env "d" * (env "d" + env "e" * w)) (env "d" * env "e") t := by
      have := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).const_mul (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hCi := hC.inv (mul_ne_zero hd0 hD0)
    refine ((((hasDerivAt_id' t).mul hP).mul hCi).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id]
    have hLq : (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q =
        (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hLq]
    have r1 : ((env "d" * (env "d" + env "e" * t)) ^ 2)⁻¹ = (env "d")⁻¹ ^ 2 * (env "d" + env "e" * t)⁻¹ ^ 2 := by
      rw [mul_pow, mul_inv, inv_pow, inv_pow]
    have r2 : (env "d" * (env "d" + env "e" * t))⁻¹ = (env "d")⁻¹ * (env "d" + env "e" * t)⁻¹ := mul_inv _ _
    have r3 : ((env "d" + env "e" * t) ^ 2)⁻¹ = (env "d" + env "e" * t)⁻¹ ^ 2 := (inv_pow _ _).symm
    rw [show -(env "d" * env "e") / (env "d" * (env "d" + env "e" * t)) ^ 2 =
        -(env "d" * env "e") * ((env "d")⁻¹ ^ 2 * (env "d" + env "e" * t)⁻¹ ^ 2) by rw [div_eq_mul_inv, r1], r2, r3]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    have hdd := mul_inv_cancel₀ hd0
    have hDD := mul_inv_cancel₀ hD0
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) = Y
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    generalize (env "d" + env "e" * t)⁻¹ = Di at hDD ⊢
    simp only [hp, hn]
    linear_combination ((q : ℝ) * Y * env "b" * di * Di) * htX +
      (Y * (env "a" + env "b" * Lg) * Di * (Di - t * env "e" * di * Di)) * hdd -
      (Y * (env "a" + env "b" * Lg) * Di * di) * hDD

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.3 #10** with `2 d (q + 1) ≠ 0` and `q < -1`, over ℝ: `2 (q + 1) ((d + e x²) - e x²) = 2 (q + 1) d`. -/
theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : (2 * env "d" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkn] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body →
      (env "d" + env "e" * w ^ 2) ≠ 0 ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkn, h2] at h
    first | exact ⟨h.1 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1 (by omega), h.2⟩ | (trace_state; sorry)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      obtain ⟨h1, h3, h4⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, e2, h2]
      first | exact fun _ => h1 | exact ⟨fun _ => h1, h3, h4⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h3, h4⟩ := hD w hw
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e2, hkn, h2, hm1]
    exact ⟨⟨fun _ => h1, h3, h4⟩, by simpa using hW'⟩
  · simp only [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hQ0, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (l + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, e2, h2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j))) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, e2, hkn, h2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body = (env "d" + env "e" * t ^ 2) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkq, hkn, h2]
    set u := (2 * env "d" * (env "q" + 1))⁻¹ with hu_def
    have hU : (2 * env "d" * (env "q" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => -1 * w * (env "d" + env "e" * w ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u + env "b" * env "n" * u * Φ "I1" w +
          (2 * env "q" + 3) * u * Φ "I2" w := by
      funext w
      simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e2, hkn, h2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; ring1)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hQ0)) hQd
    refine ((((((hasDerivAt_id' t).const_mul (-1)).mul hQp).mul hd1).mul_const u).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply, id]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hQ0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" + env "e" * t ^ 2) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [h_q, h_n] at hU ⊢
    push_cast
    linear_combination (V * (env "a" + env "b" * Lg)) * hU - (V * (env "d" + env "e" * t ^ 2) * env "b" * u) * htX

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.3 #7** with `b n (p + 1) ≠ 0`, `p < -1` and `q > 0`, over ℝ: integration by parts,
the terms in `(a + b log (c xⁿ))^(p+1)` cancel and `x (n/x) = n`. -/
theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, hkn] at h
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hp : env "p" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hi : i < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
    rw [hp] at hgp; exact_mod_cast hgp
  have hl : 0 < l := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [hq] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "q" + -1 * 1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have e1' : intValue? (env "q" + -1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have e2 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      ((j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j) ∧ env "a" + env "b" * Real.log (env "c" * w ^ j) ≠ 0 := by
    intro w h
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, hkn] at h
    first | exact ⟨h.2.1, h.2.2 (by omega)⟩ | exact ⟨⟨h.2.1.1, h.2.1.2⟩, h.2.2 (by omega)⟩ | (trace_state; sorry)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      obtain ⟨h1, h2⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkq, hkn, e1, e1', e2]
      first
        | exact ⟨fun h => absurd h (by omega), h1, fun _ => h2⟩
        | exact ⟨fun h => absurd h (by omega), h1.1, h1.2, fun _ => h2⟩
        | exact ⟨fun h => absurd h (by omega), ⟨h1, fun _ => h2⟩⟩
        | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkq, hkn, e2, hm1]
    first
      | exact ⟨⟨fun h => absurd h (by omega), h1, fun _ => h2⟩, hW'⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), h1, fun _ => h2⟩, hW'⟩, hW'⟩
      | (trace_state; sorry)
  · simp only [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨⟨-, hc0⟩, hL0⟩ := hD t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (l - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', e2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkq, hkn, e2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body =
        (env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i := by
      simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkq, hkp, hkn]
    set u := (env "b" * env "n" * (env "p" + 1))⁻¹ with hu_def
    have hU : env "b" * env "n" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => w * (env "d" + env "e" * w) ^ l * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ (i + 1) * u +
          env "d" * env "q" * u * Φ "I1" w + -1 * (env "q" + 1) * u * Φ "I2" w := by
      funext w
      simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkq, hkn, e2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ j)) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hlin : HasDerivAt (fun w => env "d" + env "e" * w) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow l _ (Or.inr hl.le)) hlin
    have hLd := (hasDerivAt_zpow (i + 1) _ (Or.inl hL0)).comp t hd1
    refine (((((hasDerivAt_id' t).mul hDd).mul hLd).mul_const u).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply, id]
    have hZ : (env "d" + env "e" * t) ^ l = (env "d" + env "e" * t) ^ (l - 1) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hZ, Toolkit.zpow_add_one_of _ _ (Or.inl hL0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" + env "e" * t) ^ (l - 1) = Z
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i = Y
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hq, hp, hn] at hU ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * Y) * hU + (Z * (env "d" + env "e" * t) * Y * ((i : ℝ) + 1) * env "b" * u) * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.3 #15: rewriting as the same integral. -/
theorem rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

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

/-- 3.1.3 #10: splitting into two integrals. -/
theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.3 #7: splitting into two integrals. -/
theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hl1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (q + (-1)) = P.pow (d + e * t) q / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + (-1)) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.result rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  obtain ⟨Hg1, H1, -, -, -, -, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1) (r := P.pow (a + b
      * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : e * (q + 1) ≠ 0 := by
    rw [show e * (q + 1) = e * (q + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨hp1.1, ⟨H9, H10⟩, hp5.1⟩, (L.pow.ne_zero _ _ H9)⟩, ⟨⟨⟨⟨hp1.1, ⟨H9, H10⟩, H11⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) p = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.conditions rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.body rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.result rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d + e * x ^ 2) 2
      * (d + e * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hn2 : d * I.root (d + e * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + e * x ^ 2) 2 = d * I.root (d + e * x ^ 2) 2 by ring]
    exact mul_ne_zero (H4) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨⟨⟨H6, H7⟩, hr1, hn2⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H7 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : I.root (d + e * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx4 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize I.root (d + e * x ^ 2) 2 = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads], fun E _ =>
    rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

